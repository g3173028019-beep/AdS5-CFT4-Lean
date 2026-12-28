import AdS5CFT4.Perturbative.BFKLPlaneMeasure
import AdS5CFT4.Perturbative.BFKLSpectralPeriods
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Exact LL zero-conformal-spin characteristic function and intercept

The normalized real Cartesian dipole kernel acts on every real part of
the Fourier–Mellin spectral modes. Strict maximality and diffusion follow
from a positive convergent spectral deficit, not a Taylor expansion of an
assumed digamma formula. ν is conjugate to log(r²), hence our w=2ν. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real MeasureTheory Filter Set
set_option linter.unusedSimpArgs false

def loss (w x:ℝ):=(1-cos (w*x))*transfer x
def sine (w x:ℝ):=sin (w*x)*transfer x
def coeff (w:ℝ):=4*log 2-4*∑'n,band (oddFreq n) w
def test (t w x:ℝ):=cos (t+w*x)

theorem test_bound (t w x:ℝ): |test t w x-test t w 0|≤|w| *|x|:=by
  simpa only [test,mul_zero,add_zero,add_sub_cancel_left,abs_mul] using abs_cos_sub_cos_le (t+w*x) t
theorem sine_bound (w x:ℝ): |sin (w*x)|≤|w| *|x|:=by simpa using abs_sin_sub_sin_le (w*x) 0
theorem spectral_L1 (w:ℝ):Integrable (loss w) ∧ Integrable (sine w):=by
  have I:=major_L1.const_mul |w|
  have B (x:ℝ) {z:ℝ} (Z:|z|≤|w| *|x|): ‖z*transfer x‖≤|w| *major x:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (transfer_nonneg _)]
    exact (mul_le_mul_of_nonneg_right Z (transfer_nonneg _)).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (collinear_major _) (abs_nonneg _))
  constructor
  · apply I.mono' (show Measurable (loss w) by unfold loss transfer;fun_prop).aestronglyMeasurable
    apply Eventually.of_forall;intro x;apply B
    simpa only [test,zero_add,mul_zero,cos_zero,abs_sub_comm (1:ℝ) (cos _)] using test_bound 0 w x
  · apply I.mono' (show Measurable (sine w) by unfold sine transfer;fun_prop).aestronglyMeasurable
    exact Eventually.of_forall (fun x=>B x (sine_bound w x))

theorem loss_read (w:ℝ):(∫x:ℝ,loss w x)=4*π*∑'n,band (oddFreq n) w:=by
  have E (x:ℝ):loss w x=2*π*excess w |x|:=by
    unfold loss transfer excess
    have P:cos (w*|x|)=cos (w*x):=by
      rcases le_or_gt 0 x with H|H
      · rw [abs_of_nonneg H]
      · rw [abs_of_neg H,mul_neg,cos_neg]
    rw [P];ring
  simp_rw [E];rw [integral_const_mul,integral_comp_abs (f:=excess w),(measure_bands w).2];ring
theorem sine_read (w:ℝ):(∫x:ℝ,sine w x)=0:=by
  have O (x:ℝ):sine w (-x)= -sine w x:=by simp [sine,transfer,mul_neg]
  have N:=integral_neg_eq_self (sine w) volume;simp_rw [O,integral_neg] at N;linarith

theorem unit_action (t w:ℝ):
    Integrable (dipole (test t w)) ∧ (∫z:ℂ,dipole (test t w) z)/(2*π)=cos t*coeff w:=by
  have M:Measurable (test t w):=by unfold test;fun_prop
  obtain ⟨I,H⟩:=true_plane M (abs_nonneg w) (test_bound t w)
  refine ⟨I,H.trans ?_⟩
  have E:logShell (test t w)=fun x=>cos t*base x-cos t*loss w x-sin t*sine w x:=by
    funext x;simp [logShell,test,loss,sine,cos_add];ring
  obtain ⟨U,V⟩:=spectral_L1 w
  have II:Integrable (fun x=>cos t*base x-cos t*loss w x):=(base_L1.const_mul _).sub (U.const_mul _)
  rw [E];dsimp only;rw [integral_sub II (V.const_mul _),integral_sub (base_L1.const_mul _) (U.const_mul _)]
  simp only [integral_const_mul,base_mass,loss_read,sine_read,mul_zero,sub_zero,coeff];field_simp [pi_ne_zero]

theorem leading_intercept (w:ℝ):coeff w≤4*log 2 ∧ (coeff w=4*log 2 ↔ w=0):=by
  let S:=fun n=>band (oddFreq n) w
  have P:0≤∑'n,S n:=tsum_nonneg (fun n=>band_nonneg (oddFreq_pos n) w)
  constructor
  · unfold coeff;change 4*log 2-4*∑'n,S n≤_;linarith
  · constructor
    · intro A;by_contra N
      have D:0<S 0:=by unfold S band oddFreq;positivity
      have T: S 0≤∑'n,S n:=(band_sum w).le_tsum 0 (fun n _=>band_nonneg (oddFreq_pos n) w)
      change 4*log 2-4*∑'n,S n=4*log 2 at A;linarith
    · rintro rfl;simp [coeff,band]

theorem diffusion_error (ν:ℝ):
    0≤coeff (2*ν)-(4*log 2-14*Konishi.zeta 3*ν^2) ∧
      coeff (2*ν)-(4*log 2-14*Konishi.zeta 3*ν^2)≤62*Konishi.zeta 5*ν^4:=by
  let w:=2*ν
  let err:=fun n=>w^2*oddZ 3 n-band (oddFreq n) w
  have B (n:ℕ):0≤err n ∧ err n≤w^4*oddZ 5 n:=by
    let a:=oddFreq n;have A:0<a:=oddFreq_pos n
    have X:err n=w^4/(a^3*(a^2+w^2)):=by
      change w^2*(1/a^3)-band a w=_;unfold band;field_simp [A.ne',show a^2+w^2≠0 by positivity];ring
    rw [X];refine ⟨by positivity,?_⟩;change _≤w^4*(1/a^5);rw [←div_eq_mul_one_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity);nlinarith [mul_nonneg (pow_nonneg A.le 3) (sq_nonneg w)]
  have E:=((odd_zeta (s:=3) (by norm_num)).mul_left (w^2)).sub (band_sum w).hasSum
  have U:∑'n,err n≤w^4*((1-1/(2:ℝ)^5)*Konishi.zeta 5):=by
    rw [←((odd_zeta (s:=5) (by norm_num)).mul_left (w^4)).tsum_eq]
    exact E.summable.tsum_le_tsum (fun n=>(B n).2) (((odd_zeta (s:=5) (by norm_num)).mul_left (w^4)).summable)
  have X:(∑'n,err n)=w^2*((1-1/(2:ℝ)^3)*Konishi.zeta 3)-∑'n,band (oddFreq n) w:=E.tsum_eq
  have L:0≤∑'n,err n:=tsum_nonneg (fun n=>(B n).1)
  rw [X] at L U;unfold w at L U;unfold coeff;constructor <;>norm_num at * <;>linarith

end AdS5CFT4.Perturbative.Regge
#print axioms AdS5CFT4.Perturbative.Regge.unit_action
#print axioms AdS5CFT4.Perturbative.Regge.diffusion_error
