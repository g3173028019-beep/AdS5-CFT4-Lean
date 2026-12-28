import AdS5CFT4.Gauge.RindlerBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Genuine analytic lower boost-time KMS strip for the selected
scalar-primary vacuum two-point form. There is no crossing of the
principal-log cut inside −2π<Im(z)<0, even when the spatial separation
vanishes. Exact regulator reflection exchanges Lorentzian operator
order. Distributional coincident boundary values and the full
interacting operator-algebra KMS theorem are not asserted here. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Set Complex
def strip: Set ℂ:={z | -2*Real.pi<z.im ∧ z.im<0}
def chord(h:ℝ)(z:ℂ):ℂ:=(h:ℂ)-Complex.cosh z
def primary(Δ h:ℝ)(z:ℂ):ℂ:=Complex.exp (-(Δ:ℂ)*Complex.log (chord h z))
theorem cosh_parts (z:ℂ):
    (Complex.cosh z).re=Real.cosh z.re*Real.cos z.im ∧
      (Complex.cosh z).im=Real.sinh z.re*Real.sin z.im:=by
  have E:(Complex.cosh z)=
      (Real.cosh z.re:ℂ)*(Real.cos z.im:ℂ)+(Real.sinh z.re:ℂ)*(Real.sin z.im:ℂ)*I:=by
    nth_rw 1 [←Complex.re_add_im z]
    rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
    simp only [←Complex.ofReal_cosh,←Complex.ofReal_cos,←Complex.ofReal_sinh,←Complex.ofReal_sin]
    ring
  rw [E]
  constructor <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;>ring
theorem cos_lt_one_open {θ:ℝ}(hp:0<θ)(hq:θ<2*Real.pi):Real.cos θ<1:=by
  have S:0<Real.sin (θ/2):=sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have E:=Real.cos_two_mul' (θ/2)
  rw [show 2*(θ/2)=θ by ring] at E
  nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
theorem sin_nonzero_open {θ:ℝ}(hp:0<θ)(hq:θ<2*Real.pi)(hm:θ≠Real.pi):Real.sin θ≠0:=by
  rcases lt_or_gt_of_ne hm with H|H
  · exact (sin_pos_of_pos_of_lt_pi hp H).ne'
  · rw [show θ=(θ-Real.pi)+Real.pi by ring,Real.sin_add_pi]
    exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
theorem sinh_nonzero {x:ℝ}(hx:x≠0):Real.sinh x≠0:=by
  rcases lt_or_gt_of_ne hx with H|H
  · rw [show x= -(-x) by ring,Real.sinh_neg]
    exact neg_ne_zero.mpr (sinh_pos_iff.mpr (by linarith)).ne'
  · exact (sinh_pos_iff.mpr H).ne'
theorem chord_slit {h:ℝ}(H:1≤h){z:ℂ}(Z:z∈strip):chord h z∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff]
  have R:(chord h z).re=h-Real.cosh z.re*Real.cos z.im:=by simp [chord,(cosh_parts z).1]
  have J:(chord h z).im= -Real.sinh z.re*Real.sin z.im:=by simp [chord,(cosh_parts z).2,neg_mul]
  have hp:0< -z.im:=by have := Z.2;linarith
  have hq:-z.im<2*Real.pi:=by have := Z.1;linarith
  by_cases u:z.re=0
  · left
    rw [R,u,Real.cosh_zero,one_mul,←Real.cos_neg z.im]
    linarith [cos_lt_one_open hp hq]
  by_cases θ:-z.im=Real.pi
  · left
    rw [R,←Real.cos_neg z.im,θ,Real.cos_pi]
    have := Real.cosh_pos z.re
    linarith
  · right
    rw [J]
    have A:=sin_nonzero_open hp hq θ
    rw [Real.sin_neg] at A
    exact mul_ne_zero (neg_ne_zero.mpr (sinh_nonzero u)) (neg_ne_zero.mp A)
theorem actual_primary_holomorphic (Δ:ℝ){h:ℝ}(H:1≤h):
    DifferentiableOn ℂ (primary Δ h) strip:=by
  intro z hz
  have C:DifferentiableAt ℂ (chord h) z:=(differentiableAt_const (c:=(h:ℂ))).sub Complex.differentiableAt_cosh
  unfold primary
  exact (((Complex.differentiableAt_log (chord_slit H hz)).comp z C).const_mul (-(Δ:ℂ))).cexp.differentiableWithinAt
def period:ℂ:=(2*(Real.pi:ℂ))*I
theorem cosh_periodic (z:ℂ):Complex.cosh (z-period)=Complex.cosh z:=by
  unfold period
  rw [Complex.cosh_sub,Complex.cosh_mul_I,Complex.sinh_mul_I,Complex.cos_two_pi,Complex.sin_two_pi]
  ring
theorem exact_KMS_reflection(Δ h:ℝ)(z:ℂ):primary Δ h (z-period)=primary Δ h (-z):=by
  unfold primary chord
  rw [cosh_periodic,Complex.cosh_neg]
theorem strip_reversal {z:ℂ}(H:z∈strip): -z-period∈strip:=by
  have E:(-z-period).im= -z.im-2*Real.pi:=by simp [period,Complex.mul_im]
  change -2*Real.pi<(-z-period).im ∧ (-z-period).im<0
  rw [E]
  exact ⟨by linarith [H.2],by linarith [H.1]⟩
theorem interior_order_exchange (Δ h:ℝ){z:ℂ}(H:z∈strip):
    -z-period∈strip ∧ primary Δ h (-z-period)=primary Δ h z:=by
  refine ⟨strip_reversal H,?_⟩
  simpa using exact_KMS_reflection Δ h (-z)
#print axioms chord_slit
#print axioms actual_primary_holomorphic
#print axioms interior_order_exchange
end AdS5CFT4.Gauge.Rindler
