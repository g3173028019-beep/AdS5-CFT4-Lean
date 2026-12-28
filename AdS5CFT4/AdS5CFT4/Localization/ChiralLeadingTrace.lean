import AdS5CFT4.Localization.ChiralFermiGrade
/-! # The leading homogeneous operator is the ordinary trace power
This distinguishes the single-trace chiral primary from an arbitrary
linear combination of orthogonal degree-J hooks. -/
open Filter Finset Real Matrix
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.ChiralLeadingTrace
open WilsonMultiplicative ChiralSlater ChiralFermiEdge ChiralFermiGrade

def mono {N} (a : Fin N→ℕ) : Orbitals N := fun j z ↦z^(a j)
def reduced (n : ℕ) (r x : ℝ) := hfun n (r*x)/r^n

theorem high_hermite (n : ℕ) (x : ℝ) : Tendsto (fun r ↦reduced n r x) atTop (𝓝 (x^n)) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [reduced,hfun,hermiteR_zero] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop))
  | one =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r h
    simp [reduced,hfun,hermiteR_raise,hermiteR_zero,h.ne']
  | more n h0 h1 =>
    have V := tendsto_inv_atTop_zero (𝕜:=ℝ)
    have T := (h1.const_mul x).sub (((V.pow 2).const_mul ((n:ℝ)+1)).mul h0)
    have E (r : ℝ) (h : 0<r) : reduced (n+2) r x=
        x*reduced (n+1) r x-(((n:ℝ)+1)*(r⁻¹)^2)*reduced n r x := by
      unfold reduced
      have A := xh (n+1) (r*x)
      simp only [Nat.add_sub_cancel,Nat.cast_succ] at A
      rw [pow_succ r (n+1),pow_succ r n,inv_pow]
      field_simp [h.ne',pow_ne_zero n h.ne']
      linear_combination (norm:=ring_nf) -A
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero] at T
    rw [show x*x^(n+1)=x^(n+2) by ring] at T
    apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r h using (E r h).symm

theorem top_alternant {N} (a : Fin N→ℕ) (x : cartan N) :
    Tendsto (fun r : ℝ ↦S (wave a) (fun i ↦r*x i)/r^(∑i,a i)) atTop (𝓝 (S (mono a) x)) := by
  rw [expansion (mono a)]
  have E (r : ℝ) : S (wave a) (fun i ↦r*x i)/r^(∑i,a i)=
      ∑p : Equiv.Perm (Fin N),eps p*∏i,reduced (a (p i)) r (x i) := by
    rw [expansion,Finset.sum_div]
    apply sum_congr rfl;intro p _
    simp only [reduced,wave,prod_div_distrib,prod_pow_eq_pow_sum,Equiv.sum_comp p a];ring
  simp_rw [E]
  apply tendsto_finsetSum;intro p _
  exact (tendsto_finsetProd _ (fun i _ ↦high_hermite (a (p i)) (x i))).const_mul _

theorem mono_ground {N} (x : cartan N) : S (mono Fin.val) x=(vandermonde x).det := rfl

theorem top_particle {N J : ℕ} (j : Fin N) (x : cartan N) (inj : Function.Injective x) :
    Tendsto (fun r : ℝ ↦particle j J (fun i ↦r*x i)/r^J) atTop
      (𝓝 (S (mono (level j J)) x/(vandermonde x).det)) := by
  have T := (top_alternant (level j J) x).div (top_alternant Fin.val x)
    (by rw [mono_ground];exact Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  rw [mono_ground,degree_sum] at T
  apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Pi.div_apply];unfold particle excited ground;rw [pow_add]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  have e : r^(∑i : Fin N,i.val)≠0 := pow_ne_zero _ hr.ne'
  field_simp [e]

theorem mon_sum {N J : ℕ} (jpos : 0<J) (x : cartan N) :
    (∑j∈occupiedEdge N J,S (mono (level j J)) x)=(∑i,x i^J)*(vandermonde x).det := by
  rw [←mono_ground,one_body (mono (Fin.val : Fin N→ℕ)) (fun z : ℝ ↦z^J) x]
  have E (j : Fin N) : marked (mono Fin.val) j (fun z : ℝ ↦z^J)=mono (level j J) := by
    funext i z;by_cases h : i=j <;> simp [marked,mono,level,h,pow_add,mul_comm]
  simp_rw [E]
  apply sum_subset (filter_subset _ _) ;intro j _ notin
  have below : j.val+J<N := by simpa [occupiedEdge] using notin
  let i : Fin N := ⟨j.val+J,below⟩
  have ne : i≠j := by intro eq;have:=congrArg Fin.val eq;dsimp only [i] at this;omega
  apply Matrix.det_zero_of_column_eq ne;intro k;simp [mono,level,ne,i]

theorem top_trace {N J : ℕ} (jpos : 0<J) (x : cartan N) (inj : Function.Injective x) :
    Tendsto (fun r : ℝ ↦powerPrimary N J (fun i ↦r*x i)/r^J) atTop (𝓝 (∑i,x i^J)) := by
  have T:=tendsto_finsetSum (occupiedEdge N J) (fun j _ ↦top_particle (J:=J) j x inj)
  simpa only [←Finset.sum_div,powerPrimary,mon_sum jpos x,mul_div_cancel_right₀ _ (Matrix.det_vandermonde_ne_zero_iff.mpr inj)] using T

#print axioms top_trace
end AdS5CFT4.Localization.ChiralLeadingTrace


