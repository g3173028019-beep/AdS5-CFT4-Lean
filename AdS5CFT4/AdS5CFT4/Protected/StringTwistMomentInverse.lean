import AdS5CFT4.Protected.PositiveStringMomentMeasure
noncomputable section
namespace AdS5CFT4.Protected.PositiveStringMoment
open Real Filter
open scoped Topology Classical
variable {ι:Type*}
def ratio(τ:ℝ):ℝ:=4/τ^2
def level(j:ℕ):ℝ:=2*sqrt ((j:ℝ)+1)
lemma ratio_pos{τ:ℝ}(h:0<τ):0<ratio τ:=by unfold ratio;positivity
/-- Exactly the positive dispersive moment family (Alday–Hansen–Silva
2204.07542, Eq4.1), with ζ(3+2a) written as its ordinary positive series.
No assumption of string level discreteness or isolated minimum. -/
def SumRule(f τ:ι→ℝ):Prop:=∀a:ℕ,HasSum (fun i=>f i*(ratio (τ i))^(3+2*a)) (∑'j,(rref j)^(3+2*a))
def model(f τ:ι→ℝ)(fp:∀i,0<f i)(tp:∀i,0<τ i)(S:SumRule f τ):MomentData ι where
 weight i:=f i*(ratio (τ i))^3
 point i:=(ratio (τ i))^2
 wpos i:=mul_pos (fp i) (pow_pos (ratio_pos (tp i)) _)
 xpos i:=pow_pos (ratio_pos (tp i)) _
 moment n:=by
  have E(i:ι):f i*(ratio (τ i))^(3+2*n)=f i*(ratio (τ i))^3*((ratio (τ i))^2)^n:=by rw [pow_add,pow_mul];ring
  have R(j:ℕ):(rref j)^(3+2*n)=wref j*xref j^n:=by unfold wref xref;rw [pow_add,pow_mul]
  simpa only [E,R] using S n
lemma ratio_level_iff{τ:ℝ}(ht:0<τ)(j:ℕ):ratio τ=rref j↔τ=level j:=by
 have D:0<(j:ℝ)+1:=by positivity
 constructor
 · intro h;unfold ratio rref at h
   field_simp [ht.ne',D.ne'] at h
   apply (sq_eq_sq₀ ht.le (by unfold level;positivity)).mp
   unfold level;rw [mul_pow,sq_sqrt D.le]
   linarith
 · intro h;rw [h];unfold ratio level rref;rw [mul_pow,sq_sqrt D.le]
   field_simp [D.ne'] <;>ring
lemma point_level_iff{τ:ℝ}(ht:0<τ)(j:ℕ):(ratio τ)^2=xref j↔τ=level j:=by
 rw [xref,sq_eq_sq₀ (ratio_pos ht).le (rref_pos j).le,ratio_level_iff ht j]
lemma ref_inj:Function.Injective xref:=by
 intro i j h
 have E: rref i=rref j:=(sq_eq_sq₀ (rref_pos i).le (rref_pos j).le).mp h
 unfold rref at E
 field_simp [show (i:ℝ)+1≠0 by positivity,show (j:ℝ)+1≠0 by positivity] at E
 exact_mod_cast (show (i:ℝ)=(j:ℝ) by linarith)
lemma reference_atom(j:ℕ):atom wref xref (xref j)=wref j:=by
 unfold atom;rw [tsum_eq_single j]
 · simp
 · intro k hk;simp [show xref k≠xref j from fun e=>hk (ref_inj e)]

theorem no_extra_points(M:MomentData ι)(i:ι):∃j:ℕ,M.point i=xref j:=by
 have A:=exact_atoms M (M.xpos i).le (forced_unit_interval M i)
 have S:=atom_summable M.weight M.point (M.point i) (mass_sum M) (fun k=>(M.wpos k).le)
 have T:0<atom M.weight M.point (M.point i):=by
  unfold atom
  have B:=S.le_tsum i (fun k _=>by split_ifs <;>simp [(M.wpos k).le])
  simp only [if_true,eq_self] at B
  exact (M.wpos i).trans_le B
 by_contra! h
 have Z:atom wref xref (M.point i)=0:=by
   unfold atom
   have E(j:ℕ):xref j≠M.point i:=fun e=>h j e.symm
   simp_rw [if_neg (E _),tsum_zero]
 rw [Z] at A
 linarith

theorem actual_only_string_twists(f τ:ι→ℝ)(fp:∀i,0<f i)(tp:∀i,0<τ i)(S:SumRule f τ)(i:ι):∃j:ℕ,τ i=2*sqrt ((j:ℝ)+1):=by
 obtain ⟨j,h⟩:=no_extra_points (model f τ fp tp S) i
 exact ⟨j,(point_level_iff (tp i) j).mp h⟩
/-- All nonzero level-δ reduced OPE weights sum to 1. This is
an actual positive measured sum, including any unresolved degeneracy. -/
theorem actual_level_weight(f τ:ι→ℝ)(fp:∀i,0<f i)(tp:∀i,0<τ i)(S:SumRule f τ)(j:ℕ):
 HasSum (fun i=>if τ i=level j then f i else 0) 1:=by
 let M:=model f τ fp tp S
 have A:=exact_atoms M (xref_pos j).le (xref_le j)
 rw [reference_atom] at A
 have E(i:ι):(if M.point i=xref j then M.weight i else 0)=wref j*(if τ i=level j then f i else 0):=by
  change (if (ratio (τ i))^2=xref j then f i*(ratio (τ i))^3 else 0)=_
  by_cases h:τ i=level j
  · rw [if_pos ((point_level_iff (tp i) j).mpr h),if_pos h,(ratio_level_iff (tp i) j).mpr h,wref];ring
  · simp [h,show ¬((ratio (τ i))^2=xref j) from fun G=>h ((point_level_iff (tp i) j).mp G)]
 have B:HasSum (fun i=>if M.point i=xref j then M.weight i else 0) (wref j):=by
  have H:=(atom_summable M.weight M.point (xref j) (mass_sum M) (fun i=>(M.wpos i).le)).hasSum
  exact A ▸ H
 have C:HasSum (fun i=>wref j*(if τ i=level j then f i else 0)) (wref j):=by simpa only [E] using B
 have D:=C.mul_left (wref j)⁻¹
 simpa only [←mul_assoc,inv_mul_cancel₀ (wref_pos j).ne',one_mul] using D
#print axioms no_extra_points
#print axioms actual_only_string_twists
#print axioms actual_level_weight
end AdS5CFT4.Protected.PositiveStringMoment
