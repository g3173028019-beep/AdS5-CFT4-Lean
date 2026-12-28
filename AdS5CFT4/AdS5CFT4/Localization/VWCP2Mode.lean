import AdS5CFT4.Localization.VWCP2Tail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Real (x,y) derivatives of each exact nonholomorphic flux mode.
Wirtinger derivative=(∂x+i∂y)/2; the holomorphic q-power cancels
exactly and leaves the genuine anti-holomorphic Gaussian shadow. -/
namespace AdS5CFT4.Localization.VWCP2
open Real Complex Filter Set

noncomputable def damp (k y:ℝ) := Real.exp (-2*Real.pi*k^2*y)
noncomputable def amp (k y:ℝ) := tail k y/(8*Real.pi)*Real.exp (2*Real.pi*k^2*y)
noncomputable def ampD (k y:ℝ) := 2*Real.pi*k^2*amp k y-y^(-3/2:ℝ)/(8*Real.pi)*damp k y
noncomputable def phase (k x:ℝ) := Complex.exp (Complex.ofReal (-(2*Real.pi*k^2)*x)*Complex.I)
noncomputable def correction (k x y:ℝ) := (amp k y:ℂ)*phase k x
noncomputable def shadow (k x y:ℝ) := (damp k y:ℂ)*phase k x

theorem amp_nonneg (k:ℝ) {y:ℝ} (hy:0<y) : 0≤amp k y := by
  unfold amp
  have H:=tail_nonneg k hy
  positivity

theorem amp_bound (k:ℝ) {y:ℝ} (hy:0<y) :
    amp k y≤y^(-1/2:ℝ)/(4*Real.pi)*damp k y := by
  unfold amp damp
  calc
    _ ≤ (2*y^(-1/2:ℝ)*Real.exp (-4*Real.pi*k^2*y))/(8*Real.pi)*Real.exp (2*Real.pi*k^2*y) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (tail_bound k hy) (by positivity)) (by positivity)
    _ = _ := by
      rw [show 2*y^(-1/2:ℝ)*Real.exp (-4*Real.pi*k^2*y)/(8*Real.pi)=
        (y^(-1/2:ℝ)/(4*Real.pi))*Real.exp (-4*Real.pi*k^2*y) by ring,
        mul_assoc,←Real.exp_add]
      congr 1
      congr 1
      ring

theorem amp_deriv (k:ℝ) {y:ℝ} (hy:0<y) :
    HasDerivAt (amp k) (ampD k y) y := by
  have H := ((tail_deriv k hy).div_const (8*Real.pi)).mul
    (((hasDerivAt_id' y).const_mul (2*Real.pi*k^2)).exp)
  convert H using 1
  · rfl
  · unfold ampD amp tailKernel damp
    simp only [id_eq,mul_one]
    have E:Real.exp (-4*Real.pi*k^2*y)*Real.exp (2*Real.pi*k^2*y)=Real.exp (-2*Real.pi*k^2*y) := by
      rw [←Real.exp_add];congr 1;ring
    rw [←E]
    ring

theorem phase_norm (k x:ℝ) : ‖phase k x‖=1 := by
  unfold phase
  rw [Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero]

theorem phase_deriv (k x:ℝ) :
    HasDerivAt (phase k) (Complex.ofReal (-(2*Real.pi*k^2))*Complex.I*phase k x) x := by
  unfold phase
  rw [mul_comm (Complex.ofReal (-(2*Real.pi*k^2))*Complex.I)]
  simpa only [mul_one] using
    (((hasDerivAt_id' x).const_mul (-(2*Real.pi*k^2))).ofReal_comp.mul_const Complex.I).cexp

noncomputable def corrX (k x y:ℝ) := Complex.ofReal (-(2*Real.pi*k^2))*Complex.I*correction k x y
noncomputable def corrY (k x y:ℝ) := (ampD k y:ℂ)*phase k x

theorem correction_x (k x y:ℝ) :
    HasDerivAt (fun t:ℝ=>correction k t y) (corrX k x y) x := by
  convert (phase_deriv k x).const_mul (amp k y:ℂ) using 1
  · rfl
  · unfold corrX correction;ring

theorem correction_y (k x:ℝ) {y:ℝ} (hy:0<y) :
    HasDerivAt (correction k x) (corrY k x y) y :=
  (amp_deriv k hy).ofReal_comp.mul_const _

theorem actual_mode_shadow (k x:ℝ) {y:ℝ} (hy:0<y) :
    (deriv (fun t:ℝ=>correction k t y) x+Complex.I*deriv (correction k x) y)/2 =
      -Complex.I*((y^(-3/2:ℝ)/(16*Real.pi):ℝ):ℂ)*shadow k x y := by
  rw [(correction_x k x y).deriv,(correction_y k x hy).deriv]
  unfold corrX corrY ampD shadow correction
  push_cast
  ring

theorem correction_beta (k x:ℝ) {y:ℝ} (hy:0<y) :
    correction k x y=
      ((2*y^(-1/2:ℝ)*beta (4*Real.pi*k^2*y):ℝ):ℂ)*
        Complex.exp (-(2*(Real.pi:ℂ)*(k:ℂ)^2)*Complex.I*((x:ℂ)+Complex.I*y)) := by
  rw [beta_tail k hy]
  have E : (Complex.ofReal (2*Real.pi*k^2*y))+
      Complex.ofReal (-(2*Real.pi*k^2)*x)*Complex.I =
      -(2*(Real.pi:ℂ)*(k:ℂ)^2)*Complex.I*((x:ℂ)+Complex.I*y) := by
    push_cast
    linear_combination (2*(Real.pi:ℂ)*(k:ℂ)^2*(y:ℂ))*Complex.I_sq
  unfold correction amp phase
  rw [Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc,←Complex.exp_add,E]

#print axioms correction_beta
#print axioms actual_mode_shadow
end AdS5CFT4.Localization.VWCP2
