import AdS5CFT4.Localization.DefectTopSaddle
import AdS5CFT4.Localization.Hermite
/-! # Normalize the true topological defect saddle and recover its Hermite Gram
Use actual real rescaling of the original compact measure and actual
standard Gaussian moments; no moment law is imposed by hand. The
factor in the physical twisted insertion is i L/(2π). Removing i
makes the single-charge positive real measure; the Ward identification
with the 1/2-BPS line is the input of the referenced localization.
Plans for finite N must include multitraces and are not inferred here. -/
open Real MeasureTheory Set Filter ProbabilityTheory Polynomial
open scoped Topology NNReal
noncomputable section
namespace AdS5CFT4.Localization.DefectTopMoment
open DefectTopSaddle
abbrev weight (L y:ℝ):ℝ:=sinh (L*sqrt (1-y^2))
theorem zero_outside (L y:ℝ)(H:¬y∈Ioo (-1:ℝ) 1):weight L y=0:=by
  have P:1-y^2≤0:=by
    rw [mem_Ioo,not_and_or] at H
    rcases H with H|H
    · have U:y≤ -1:=le_of_not_gt H
      nlinarith [mul_nonneg (show 0≤ -1-y by linarith) (show 0≤1-y by linarith)]
    · have U:1≤y:=le_of_not_gt H
      nlinarith [mul_nonneg (show 0≤y-1 by linarith) (show 0≤y+1 by linarith)]
  simp [weight,sqrt_eq_zero_of_nonpos P]
theorem actual_support (L:ℝ)(f:ℝ→ℝ):Function.support (fun y ↦f y*weight L y)⊆Ioo (-1:ℝ) 1:=by
  intro y H;by_contra N
  exact H (by simp [zero_outside L y N])
theorem actual_L1 (L:ℝ){f:ℝ→ℝ}(C:Continuous f):Integrable (fun y ↦f y*weight L y):=by
  apply (C.mul (show Continuous (weight L) by unfold weight;fun_prop)).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((actual_support L f).trans Ioo_subset_Icc_self)
theorem actual_interval (L:ℝ)(f:ℝ→ℝ):
    (∫y:ℝ,f y*weight L y)=∫y in (-1:ℝ)..1,f y*weight L y:=by
  exact (intervalIntegral.integral_eq_integral_of_support_subset ((actual_support L f).trans Ioo_subset_Ioc_self)).symm
theorem Jpos {L:ℝ}(H:0< L):0<J L 0:=by
  unfold J;simp only [pow_zero,one_mul]
  have V:Continuous (weight L):=by unfold weight;fun_prop
  apply (integral_pos_iff_support_of_nonneg (fun y ↦sinh_nonneg_iff.mpr (mul_nonneg H.le (sqrt_nonneg _))) (by simpa using actual_L1 L (continuous_const (y:=(1:ℝ))))).mpr
  apply (isOpen_ne_fun V continuous_const).measure_pos (μ:=volume)
  refine ⟨0,?_⟩
  change weight L 0≠0
  simpa [weight] using (sinh_pos_iff.mpr H).ne'
theorem rescale {L:ℝ}(H:0< L)(n:ℕ):
    scaled L n=(sqrt L)^(n+1)*exp (-L)*J L n:=by
  let F:ℝ→ℝ:=fun y ↦y^n*weight L y
  have Q:0<sqrt L:=sqrt_pos.mpr H
  have E(x:ℝ):x^n*K L x=(sqrt L)^n*exp (-L)*F (x/sqrt L):=by
    unfold K rad F weight
    simp only [div_pow,sq_sqrt H.le]
    field_simp [Q.ne'] <;> ring
  unfold scaled;simp_rw [E,integral_const_mul]
  rw [Measure.integral_comp_div,abs_of_pos Q,smul_eq_mul]
  change sqrt L^n*exp (-L)*(sqrt L*J L n)=_
  rw [pow_succ];ring
theorem rescaled_ratio {L:ℝ}(H:0< L)(n:ℕ):
    scaled L n/scaled L 0=(sqrt L)^n*J L n/J L 0:=by
  rw [rescale H n,rescale H 0,pow_one,pow_succ]
  have Q:=sqrt_pos.mpr H
  field_simp [Q.ne', (Jpos H).ne',exp_ne_zero] <;> ring
theorem G0:G 0=sqrt (2*π):=by
  unfold G;simp only [pow_zero,one_mul]
  rw [show (fun x:ℝ ↦exp (-x^2/2))=(fun x ↦exp (-(1/2:ℝ)*x^2)) by funext x;congr 1;ring,integral_gaussian]
  congr 1;ring
theorem normal_moment (n:ℕ):G n/G 0=tiltedMoment n 0:=by
  rw [G0,tiltedMoment,integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero,zero_mul,exp_zero,smul_eq_mul]
  unfold G
  rw [div_eq_inv_mul,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦by ring
theorem ratio_limit (n:ℕ):
    Tendsto (fun L:ℝ ↦(sqrt L)^n*J L n/J L 0) atTop (𝓝 (tiltedMoment n 0)):=by
  have Z:(G 0)/2≠0:=by rw [G0];positivity
  have D: (G n/2)/(G 0/2)=tiltedMoment n 0:=by rw [←normal_moment];ring
  have H: Tendsto (fun L:ℝ ↦scaled L n/scaled L 0) atTop (𝓝 (tiltedMoment n 0)):=by
    rw [←D];exact (moment_limit n).div (moment_limit 0) Z
  apply H.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with L P
  exact rescaled_ratio P n
def polyEval (L:ℝ)(p:ℝ[X]):ℝ:=(∫y:ℝ,p.eval (sqrt L*y)*weight L y)/J L 0
theorem polyEval_monomial (L c:ℝ)(n:ℕ):
    polyEval L (monomial n c)=c*((sqrt L)^n*J L n/J L 0):=by
  unfold polyEval;simp only [eval_monomial,mul_pow]
  have H(y:ℝ):c*(sqrt L^n*y^n)*weight L y=(c*sqrt L^n)*(y^n*weight L y):=by ring
  simp_rw [H,integral_const_mul];unfold J;ring
theorem polyEval_add (L:ℝ)(p q:ℝ[X]):
    polyEval L (p+q)=polyEval L p+polyEval L q:=by
  unfold polyEval;simp only [eval_add,add_mul]
  rw [integral_add (actual_L1 L (by fun_prop)) (actual_L1 L (by fun_prop)),add_div]
theorem polynomial_limit (p:ℝ[X]):
    Tendsto (fun L:ℝ ↦polyEval L p) atTop (𝓝 (gaussianPoly p 0)):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [polyEval_add,gaussianPoly_add]
    exact hp.add hq
  | monomial n c =>
    simp only [polyEval_monomial,gaussianPoly_monomial]
    exact (ratio_limit n).const_mul c
theorem hermite_limit (n m:ℕ):
    Tendsto (fun L:ℝ ↦polyEval L (hermiteR n*hermiteR m)) atTop
      (𝓝 (if n=m then (n.factorial:ℝ) else 0)):=by
  rw [←hermiteGram_zero_source n m];exact polynomial_limit _
#print axioms actual_interval
#print axioms ratio_limit
#print axioms hermite_limit
end AdS5CFT4.Localization.DefectTopMoment
