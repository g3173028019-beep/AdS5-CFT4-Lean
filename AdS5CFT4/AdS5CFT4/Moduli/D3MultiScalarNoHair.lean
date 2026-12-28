import AdS5CFT4.Moduli.D3MultiScalarCompact
/-! Source-free bounded static homogeneous scalar uniqueness in
the full D3 multicentre exterior. Boundary value at spatial
infinity is a common constant. Actual Green barriers dominate
the bounded scalar on each finite deleted inner sphere, so no
singular scalar source at a D3 location is implicitly introduced. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.StaticScalar
open Real Set Filter Finset
open scoped Topology BigOperators

def deletions {K:ℕ}(P:Fin K→D3Transverse)(y:D3Transverse)(ε M:ℝ)(j:Fin K):ℝ:=
    min (‖y-P j‖/2) (min 1 (ε/(M+1)))

theorem deletions_pos {K:ℕ}(P:Fin K→D3Transverse){y:D3Transverse}(hy:y∈regular P)
    {ε M:ℝ}(ep:0<ε)(mp:0≤M)(j:Fin K):0<deletions P y ε M j:=by
  have D:0<‖y-P j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun e=>hy ⟨j,e.symm⟩))
  unfold deletions
  exact lt_min (by positivity) (lt_min zero_lt_one (by positivity))

theorem deletion_inclusion {K:ℕ}(P:Fin K→D3Transverse)(y:D3Transverse)(ε M:ℝ)(j:Fin K):
    deletions P y ε M j≤‖y-P j‖:=by
  unfold deletions
  have H:=min_le_left (‖y-P j‖/2) (min 1 (ε/(M+1)))
  linarith [norm_nonneg (y-P j)]

theorem deletion_boundary_dominates {K:ℕ}(P:Fin K→D3Transverse){y w:D3Transverse}
    (hy:y∈regular P){ε M:ℝ}(ep:0<ε)(mp:0≤M)(j:Fin K)
    (he:‖w-P j‖=deletions P y ε M j):M+1≤ε*barrier P w:=by
  let ρ:=deletions P y ε M j
  have pos:0<ρ:=deletions_pos P hy ep mp j
  have B:ρ≤min 1 (ε/(M+1)):=by unfold ρ deletions;exact min_le_right _ _
  have one:ρ≤1:=B.trans (min_le_left _ _)
  have E:ρ≤ε/(M+1):=B.trans (min_le_right _ _)
  have H:ρ^4≤ρ:=pow_le_of_le_one pos.le one (by decide)
  have L:ρ^4*(M+1)≤ε:=
    (mul_le_mul_of_nonneg_right H (by positivity)).trans
      ((le_div_iff₀ (by positivity : 0<M+1)).mp E)
  have v:M+1≤ε/ρ^4:=(le_div_iff₀ (pow_pos pos 4)).mpr (by simpa [mul_comm] using L)
  have D:=barrier_dominates P j w
  rw [he] at D
  have F:=mul_le_mul_of_nonneg_left D ep.le
  exact v.trans (by simpa only [ρ,div_eq_mul_inv,one_mul] using F)

theorem bounded_harmonic_upper {K:ℕ}(P:Fin K→D3Transverse){f:D3Transverse→ℝ}{d:Grad}{D:Hess}
    (jets:Jets (regular P) f d D)(cont:ContinuousOn f (regular P))
    (harm:∀y∈regular P,lap D y=0)(M:ℝ)(mp:0≤M)(bound:∀y∈regular P,f y≤M)
    (far:∀ε>0,∃R:ℝ,∀y∈regular P,R≤‖y‖→f y≤ε)
    {y:D3Transverse}(hy:y∈regular P):f y≤0:=by
  by_contra! h
  let ε:=f y/(2*(1+barrier P y))
  have ep:0<ε:=div_pos h (by linarith [barrier_nonnegative P y])
  have E:ε*(1+barrier P y)=f y/2:=by
    unfold ε
    field_simp [show 1+barrier P y≠0 by linarith [barrier_nonnegative P y]]
  obtain ⟨R0,Rfar⟩:=far ε ep
  let R:=|R0|+‖y‖+1
  have Rp:0<R:=by unfold R;positivity
  have Ry:‖y‖<R:=by unfold R;linarith [abs_nonneg R0]
  have RR:R0≤R:=by unfold R;linarith [le_abs_self R0,norm_nonneg y]
  let ρ:=deletions P y ε M
  have rp:∀j,0<ρ j:=deletions_pos P hy ep mp
  have reg:region P ρ R⊆regular P:=region_reg P ρ R rp
  have yreg:y∈region P ρ R:=⟨Ry.le,deletion_inclusion P y ε M⟩
  let δ:=f y/(4*(1+R^2))
  have dp:0<δ:=div_pos h (by positivity)
  have de:δ*(1+R^2)=f y/4:=by unfold δ;field_simp [show 1+R^2≠0 by positivity]
  have δbound:δ*R^2<f y/4:=by linarith
  have positive:0<penalized P f ε δ R y:=by
    rw [penalized_formula,E]
    have H:0≤δ*‖y‖^2:=by positivity
    nlinarith only [H,δbound,h]
  have negNorm(w:D3Transverse)(hw:w∈region P ρ R):δ*(‖w‖^2-R^2)≤0:=
    mul_nonpos_of_nonneg_of_nonpos dp.le (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hw.1 2))
  have outer(w:D3Transverse)(hw:w∈region P ρ R)(he:‖w‖=R):penalized P f ε δ R w≤0:=by
    rw [penalized_formula]
    have ff:f w≤ε:=Rfar w (reg hw) (he.symm ▸ RR)
    have bb:=mul_nonneg ep.le (barrier_nonnegative P w)
    linarith [negNorm w hw]
  have inner(w:D3Transverse)(hw:w∈region P ρ R)(he:∃j,‖w-P j‖=ρ j):penalized P f ε δ R w≤0:=by
    obtain ⟨j,hj⟩:=he
    rw [penalized_formula]
    have H:=deletion_boundary_dominates P hy ep mp j hj
    linarith [bound w (reg hw),negNorm w hw]
  exact (not_le_of_gt positive (no_positive_strict_penalized P ρ R rp jets cont harm ε δ dp outer inner yreg))

theorem bounded_harmonic_zero {K:ℕ}(P:Fin K→D3Transverse){f:D3Transverse→ℝ}{d:Grad}{D:Hess}
    (jets:Jets (regular P) f d D)(cont:ContinuousOn f (regular P))
    (harm:∀y∈regular P,lap D y=0)(M:ℝ)(mp:0≤M)(bound:∀y∈regular P,|f y|≤M)
    (far:∀ε>0,∃R:ℝ,∀y∈regular P,R≤‖y‖→|f y|≤ε)
    {y:D3Transverse}(hy:y∈regular P):f y=0:=by
  have A:=bounded_harmonic_upper P jets cont harm M mp
    (fun y hy=>(le_abs_self _).trans (bound y hy))
    (fun ε ep=>by obtain ⟨R,hR⟩:=far ε ep;
                  exact ⟨R,fun y hy h=>(le_abs_self _).trans (hR y hy h)⟩) hy
  have J:Jets (regular P) (fun y=> -f y) (fun y i=> -d y i) (fun y i j=> -D y i j):=by
    simpa only [neg_one_mul] using jets.scale (-1)
  have H:∀y∈regular P,lap (fun y i j=> -D y i j) y=0:=by
    intro y hy;unfold lap;rw [sum_neg_distrib];exact neg_eq_zero.mpr (harm y hy)
  have B:=bounded_harmonic_upper P J cont.neg H M mp
    (fun y hy=>(neg_le_abs _).trans (bound y hy))
    (fun ε ep=>by obtain ⟨R,hR⟩:=far ε ep;
                  exact ⟨R,fun y hy h=>(neg_le_abs _).trans (hR y hy h)⟩) hy
  linarith

theorem actual_common_throat_value {K:ℕ}(kp:0<K)(h c:ℝ)(hp:0≤h)
    (P:Fin K→D3Transverse)(Q:Fin K→ℝ)(qp:∀i,0<Q i)
    {f:D3Transverse→ℝ}{d:Grad}{D:Hess}(jets:Jets (regular P) f d D)
    (cont:ContinuousOn f (regular P))(eom:∀y∈regular P,bulkKG h P Q d y=0)
    (M:ℝ)(mp:0≤M)(bound:∀y∈regular P,|f y-c|≤M)
    (far:∀ε>0,∃R:ℝ,∀y∈regular P,R≤‖y‖→|f y-c|≤ε)
    {y:D3Transverse}(hy:y∈regular P):f y=c:=by
  have J:Jets (regular P) (fun y=>f y-c) d D:=by
    simpa only [add_zero,sub_eq_add_neg] using jets.add (Jets.const (regular P) (-c))
  have H:∀w∈regular P,lap D w=0:=by
    intro w hw
    have E:=eom w hw
    rw [actual_static_operator kp h hp P Q qp d D hw (jets.second w hw)] at E
    exact (div_eq_zero_iff.mp E).resolve_right (sqrt_pos.mpr (multiWarp_positive kp hp P Q qp w hw)).ne'
  exact sub_eq_zero.mp (bounded_harmonic_zero P J (cont.sub continuousOn_const) H M mp bound far hy)

#print axioms deletion_boundary_dominates
#print axioms bounded_harmonic_upper
#print axioms bounded_harmonic_zero
#print axioms actual_common_throat_value
end AdS5CFT4.Moduli.Multi.StaticScalar
