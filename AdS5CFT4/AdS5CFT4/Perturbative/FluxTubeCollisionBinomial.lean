import AdS5CFT4.Perturbative.FluxTubeCollisionEuler
import Mathlib.Analysis.Analytic.Binomial

/-! Genuine complex Gauss moment expansion. Use Mathlib's analytic
complex binomial series, integrate each term on the true sigmoid
Euler chart, and dominate the sum of integrated norms by the
absolutely convergent binomial series on the real interior disk.
The collision weights are arbitrary positive-real-part complex
a,b, not only integer or real equal weights. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Collision
open Real MeasureTheory Filter Set
open AdS5CFT4.SUSY.BetaContour
open scoped Topology

def chooseA(a:ℂ)(n:ℕ):ℂ:=Ring.choose (a+n-1) n

theorem binomial_sum(a z:ℂ)(Z:‖z‖<1):
    HasSum (fun n:ℕ=>chooseA a n*z^n) (1/(1-z)^a):=by
  have H:=Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a
  have E:z∈Metric.eball (0:ℂ) 1:=by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa [Metric.mem_ball] using Z
  have T:=H.hasSum E
  simpa [FormalMultilinearSeries.ofScalars_apply_eq,chooseA,smul_eq_mul,mul_comm] using T

theorem binomial_abs(a z:ℂ)(Z:‖z‖<1):
    Summable (fun n:ℕ=>‖chooseA a n*z^n‖):=by
  let p:=FormalMultilinearSeries.ofScalars ℂ (𝕜:=ℂ) (chooseA a)
  have H:HasFPowerSeriesOnBall (fun z:ℂ=>1/(1-z)^a) p 0 1:=
    Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a
  have E:z∈Metric.eball (0:ℂ) 1:=by
    rw [←ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa [Metric.mem_ball] using Z
  have F:z∈Metric.eball (0:ℂ) p.radius:=Metric.eball_subset_eball H.r_le E
  have V:=p.summable_norm_apply F
  simpa [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using V

theorem shift_beta(a b:ℂ)(n:ℕ)(y:ℝ):
    L (b+n) a y=L b a y*(sigmoid y:ℂ)^n:=by
  unfold L
  rw [show (X y:ℂ)*(b+n)+(Y y:ℂ)*a=(X y:ℂ)*b+(Y y:ℂ)*a+n*(X y:ℂ) by ring,
    Complex.exp_add,Complex.exp_nat_mul]
  unfold X
  rw [←Complex.ofReal_exp,exp_log (sigmoid_pos y)]

def term(a b:ℂ)(x:ℝ)(n:ℕ)(y:ℝ):ℂ:=chooseA a n*(x:ℂ)^n*L (b+n) a y

theorem actual_term_L1 {a b:ℂ}(A:0<a.re)(B:0<b.re)(x:ℝ)(n:ℕ):Integrable (term a b x n):=by
  have E:0<(b+n).re:=by simp;positivity
  exact (Heptagon.beta_L1 E A).const_mul _

theorem actual_term_period {a b:ℂ}(A:0<a.re)(B:0<b.re)(x:ℝ)(n:ℕ):
    (∫y:ℝ,term a b x n y)=chooseA a n*(x:ℂ)^n*ratio (b+n) a:=by
  have E:0<(b+n).re:=by simp;positivity
  unfold term;rw [integral_const_mul,euler E A]

theorem actual_term_abs {a b:ℂ}(A:0<a.re)(B:0<b.re){x:ℝ}(X:0≤x)(H:x<1):
    Summable (fun n:ℕ=>∫y:ℝ,‖term a b x n y‖):=by
  have T:‖(x:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg X] using H
  let M:=∫y:ℝ,‖L b a y‖
  have S:Summable (fun n:ℕ=>‖chooseA a n*(x:ℂ)^n‖*M):=(binomial_abs a (x:ℂ) T).mul_right M
  apply Summable.of_nonneg_of_le (fun n=>integral_nonneg (fun _=>norm_nonneg _)) _ S
  intro n
  unfold M
  rw [←integral_const_mul]
  apply integral_mono (actual_term_L1 A B x n).norm ((Heptagon.beta_L1 B A).norm.const_mul _)
  intro y
  change ‖chooseA a n*(x:ℂ)^n*L (b+n) a y‖≤‖chooseA a n*(x:ℂ)^n‖*‖L b a y‖
  rw [shift_beta,norm_mul,norm_mul,norm_pow,Complex.norm_real]
  have E:‖sigmoid y‖^n≤1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (sigmoid_nonneg y)]
    exact pow_le_one₀ (sigmoid_nonneg y) (sigmoid_le_one y)
  have F:=mul_le_of_le_one_right (norm_nonneg (L b a y)) E
  exact mul_le_mul_of_nonneg_left (by simpa only [norm_mul,norm_pow,Complex.norm_real] using F) (by positivity)

theorem actual_termwise_point(a b:ℂ){x:ℝ}(X:0≤x)(H:x<1)(y:ℝ):
    HasSum (fun n:ℕ=>term a b x n y) (L b a y/(1-(x*sigmoid y:ℝ):ℂ)^a):=by
  have T:‖((x*sigmoid y:ℝ):ℂ)‖<1:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg X (sigmoid_nonneg y))]
    exact lt_of_le_of_lt (mul_le_of_le_one_right X (sigmoid_le_one y)) H
  have S:=(binomial_sum a ((x*sigmoid y:ℝ):ℂ) T).mul_left (L b a y)
  rw [mul_one_div] at S
  apply S.congr_fun
  intro n
  unfold term;rw [shift_beta];push_cast;rw [mul_pow];ring

theorem actual_core_series {a b:ℂ}(A:0<a.re)(B:0<b.re){L₀:ℝ}(H:0≤L₀):
    HasSum (fun n:ℕ=>chooseA a n*(arg L₀:ℂ)^n*ratio (b+n) a)
      (∫y:ℝ,core a b L₀ y):=by
  have X:0≤arg L₀:=by unfold arg;exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr H))
  have Y:arg L₀<1:=by unfold arg;linarith [exp_pos (-L₀)]
  have E(y:ℝ):L b a y/(1-(arg L₀*sigmoid y:ℝ):ℂ)^a=core a b L₀ y:=by
    have R:0<1-arg L₀*sigmoid y:=by rw [shifted_denominator];positivity
    rw [show 1-((arg L₀*sigmoid y:ℝ):ℂ)=((1-arg L₀*sigmoid y:ℝ):ℂ) by push_cast;rfl,
      div_eq_mul_inv,←Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr R.ne'),←Complex.ofReal_log R.le,
      shifted_denominator,log_div (by positivity) (by positivity)]
    rw [Heptagon.log_profile,←Complex.exp_add]
    unfold core edge ell
    rw [←Complex.exp_add,show log (1+exp (-y))=log (1+exp y)-y from ell_reflect y]
    congr 1
    unfold Heptagon.l
    push_cast;ring
  have J:=hasSum_integral_of_summable_integral_norm (fun n=>actual_term_L1 A B (arg L₀) n)
      (actual_term_abs A B X Y)
  simp_rw [actual_term_period A B,(actual_termwise_point a b X Y _).tsum_eq,E] at J
  exact J

#print axioms actual_core_series
end AdS5CFT4.Perturbative.FluxTube.Collision
