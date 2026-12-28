import AdS5CFT4.Moduli.D3ProductGeodesicBarrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! An actual great circle on the original unit S5, with unit-vector
constraint, complete first and second derivative jets, and arbitrary
positive angular speed. It realizes the internal momentum of the
explicit null turning trajectory, not merely a constant J parameter. -/
noncomputable section
namespace AdS5CFT4.Moduli.Causal
open Real Set Filter Metric
open scoped Topology

structure OrthoPair where
  e₀:D3Transverse
  e₁:D3Transverse
  n₀:‖e₀‖=1
  n₁:‖e₁‖=1
  orth:inner ℝ e₀ e₁=0

def OrthoPair.combine(B:OrthoPair)(a b:ℝ):D3Transverse:=a • B.e₀+b • B.e₁

theorem OrthoPair.combine_norm (B:OrthoPair)(a b:ℝ):
    ‖B.combine a b‖^2=a^2+b^2:=by
  unfold OrthoPair.combine
  rw [←real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    B.n₀,B.n₁,B.orth,show inner ℝ B.e₁ B.e₀=0 from (real_inner_comm _ _).trans B.orth]
  simp [norm_smul,Real.norm_eq_abs,B.n₀,B.n₁,sq_abs]

def greatCircle(B:OrthoPair)(ν t:ℝ):FiveSphere:=
  ⟨B.combine (cos (ν*t)) (sin (ν*t)),mem_sphere_zero_iff_norm.mpr
    ((sq_eq_sq₀ (norm_nonneg _) (zero_le_one:0≤(1:ℝ))).mp
      (by rw [B.combine_norm,one_pow];nlinarith [sin_sq_add_cos_sq (ν*t)]))⟩

def circleV(B:OrthoPair)(ν t:ℝ):D3Transverse:=
    B.combine (-ν*sin (ν*t)) (ν*cos (ν*t))

def circleA(B:OrthoPair)(ν t:ℝ):D3Transverse:=
    -(ν^2) • (greatCircle B ν t).val

theorem greatCircle_jet(B:OrthoPair)(ν t:ℝ):
    HasDerivAt (fun s=>(greatCircle B ν s).val) (circleV B ν t) t:=by
  have H:HasDerivAt (fun s:ℝ=>ν*s) ν t:=by simpa using (hasDerivAt_id t).const_mul ν
  have C:=(hasDerivAt_cos (ν*t)).comp t H
  have S:=(hasDerivAt_sin (ν*t)).comp t H
  convert (C.smul_const B.e₀).fun_add (S.smul_const B.e₁) using 1
  · rfl
  · unfold circleV OrthoPair.combine
    simp only [neg_mul]
    congr 1 <;>rw [mul_comm]

theorem greatCircle_second(B:OrthoPair)(ν t:ℝ):
    HasDerivAt (circleV B ν) (circleA B ν t) t:=by
  have H:HasDerivAt (fun s:ℝ=>ν*s) ν t:=by simpa using (hasDerivAt_id t).const_mul ν
  have C:=(hasDerivAt_cos (ν*t)).comp t H
  have S:=(hasDerivAt_sin (ν*t)).comp t H
  convert ((S.const_mul (-ν)).smul_const B.e₀).fun_add ((C.const_mul ν).smul_const B.e₁) using 1
  · rfl
  · change -(ν^2) • (cos (ν*t) • B.e₀+sin (ν*t) • B.e₁)=_
    rw [smul_add,smul_smul,smul_smul]
    congr 1 <;>congr 1 <;>ring

theorem circle_speed(B:OrthoPair){ν:ℝ}(np:0<ν)(t:ℝ):‖circleV B ν t‖=ν:=by
  apply (sq_eq_sq₀ (norm_nonneg _) np.le).mp
  rw [circleV,B.combine_norm]
  calc
    _=ν^2*(sin (ν*t)^2+cos (ν*t)^2):=by ring
    _=_:=by rw [sin_sq_add_cos_sq,mul_one]

theorem circle_EL(B:OrthoPair)(L ν t:ℝ):
    angularEL L (greatCircle B ν t) (circleA B ν t):=by
  intro q h
  unfold circleA
  rw [real_inner_smul_left,show inner ℝ (greatCircle B ν t).val q=0 from h]
  ring

#print axioms greatCircle_jet
#print axioms greatCircle_second
#print axioms circle_speed
#print axioms circle_EL
end AdS5CFT4.Moduli.Causal
