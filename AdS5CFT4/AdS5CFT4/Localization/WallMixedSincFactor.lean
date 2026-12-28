import AdS5CFT4.Localization.WallMassRayRegular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! Exact norm of the exponential divided slope in the original
T[SU(N)] determinant quotient, with the regularized sinc rather than a
zero divided by zero at a mass coincidence. -/
noncomputable section
open Real Complex Finset
namespace AdS5CFT4.Localization.WallMixed
open WallHyper WallConfluent WallEnvelope WallMassRay

theorem chord_exact(t x y:ℝ):
    ‖phase t x-phase t y‖=2*|Real.sin (π*t*(x-y))|:=by
  have H:phase t x-phase t y=phase t y*(Complex.exp (I*((q*t*(x-y):ℝ):ℂ))-1):=by
    unfold phase AdS4CFT3.Oscillatory.char
    rw [mul_sub,mul_one,←Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [H,norm_mul,norm_phase,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  unfold q
  ring_nf

theorem slope_norm(z:ℝ):‖a z‖=q*|sinc (π*z)|:=by
  by_cases H:z=0
  · subst z
    rw [a0,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold q;positivity),norm_I]
    simp [sinc_zero]
  · have J:=congrArg (fun c:ℂ↦‖c‖) (sub_phase_scale z)
    have Z:phase 1 0=1:=by unfold phase AdS4CFT3.Oscillatory.char;simp
    rw [←Z,chord_exact 1 z 0,norm_mul,Complex.norm_real,Real.norm_eq_abs] at J
    simp only [mul_one,sub_zero] at J
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero H),abs_div,abs_mul,abs_of_pos pi_pos]
    apply mul_left_cancel₀ (abs_ne_zero.mpr H)
    rw [←J]
    unfold q
    field_simp [pi_ne_zero,(abs_ne_zero.mpr H)]

theorem massPair_norm(d t x y:ℝ)(D:0<d):
    ‖massPair d t x y‖=(q*d)⁻¹*(b (π*(y-x)))⁻¹*(b (π*t*d))⁻¹*|sinc (π*t*(y-x))|:=by
  have Q:0<q:=by unfold q;positivity
  unfold massPair
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    norm_phase,slope_norm,abs_of_pos Q,abs_of_pos D,abs_of_pos (root_b_pos _),one_mul]
  rw [show π*(t*(y-x))=π*t*(y-x) by ring]
  field_simp [Q.ne',D.ne',(root_b_pos _).ne',(root_b_pos _).ne']

#print axioms chord_exact
#print axioms massPair_norm
end AdS5CFT4.Localization.WallMixed
