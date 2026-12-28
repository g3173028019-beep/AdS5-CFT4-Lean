import AdS5CFT4.Localization.LargeChargeBarnesMode
import AdS5CFT4.Localization.LargeChargeRadialLoss
/-! Genuine two-variable product Gaussian/half-line integral for a
Barnes mode in the maximal-trace heavy state. The cosine deficit has
a quadratic pointwise bound, supplying a true integrable product
envelope by the radial first moment and t³ exp(−nt). -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.LargeChargeRadial
open MassKernel JanusGaugeFrame
abbrev halfLine:Measure ℝ:=volume.restrict (Ioi (0:ℝ))
def weightGamma(n t:ℝ):ℝ:=modeWeight n t*t^2
lemma gamma_int{n:ℝ}(N:0<n):Integrable (weightGamma n) halfLine:=by
  have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=(3:ℝ))
    (by norm_num) (by norm_num) N
  simp only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one] at H
  have E(t:ℝ):weightGamma n t=(2*n)*(t^3*exp (-n*t)):=by unfold weightGamma modeWeight;ring
  rw [show weightGamma n=(fun t:ℝ↦(2*n)*(t^3*exp (-n*t))) from funext E]
  exact H.const_mul _
lemma gamma_value{n:ℝ}(N:0<n):(∫t,weightGamma n t ∂halfLine)=12/n^3:=by
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=4) (r:=n) (by norm_num) N
  norm_num at H
  have E(t:ℝ):weightGamma n t=(2*n)*(t^3*exp (-n*t)):=by unfold weightGamma modeWeight;ring
  simp_rw [E];rw [integral_const_mul]
  -- The true positive-axis Gamma integral with exponent 3.
  change (2*n)*(∫t in Ioi (0:ℝ),t^3*exp (-n*t))=_
  have J:(∫t in Ioi (0:ℝ),t^3*exp (-n*t))=6/n^4:=by
    simpa [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,
      Real.Gamma_nat_eq_factorial,div_eq_mul_inv,mul_comm] using H
  rw [J];field_simp [N.ne']
  ring
lemma gamma_nonneg{n t:ℝ}(N:0<n)(T:0<t):0 ≤ weightGamma n t:=
  mul_nonneg (weight_nonneg N T) (sq_nonneg _)

def radialArg{N:ℕ}(c:ℝ)(j:ℕ)(u:SU N):ℝ:=c*sqrt (((j:ℝ)⁻¹)*‖u‖^2)
def joint{N:ℕ}(n c:ℝ)(j:ℕ)(u:SU N)(t:ℝ):ℝ:=
  stateDensity j u*modeIntegrand n (radialArg c j u) t
lemma deficit_point{N:ℕ}(c:ℝ)(j:ℕ)(u:SU N)(t:ℝ):
    0 ≤ 1-cos (radialArg c j u*t) ∧
    1-cos (radialArg c j u*t) ≤ (c^2/2)*(((j:ℝ)⁻¹)*‖u‖^2)*t^2:=by
  refine ⟨sub_nonneg.2 (cos_le_one _),?_⟩
  have H:=Real.one_sub_sq_div_two_le_cos (x:=radialArg c j u*t)
  unfold radialArg at H ⊢
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)] at H
  nlinarith only [H]
lemma joint_bound{N:ℕ}(N2:1<N){n:ℝ}(N0:0<n)(c:ℝ)(j:ℕ)(u:SU N){t:ℝ}(T:0<t):
    ‖joint n c j u t‖ ≤ 
      ((c^2/2)*(stateDensity j u*(((j:ℝ)⁻¹)*‖u‖^2)))*weightGamma n t:=by
  have H:=deficit_point c j u t
  unfold joint modeIntegrand weightGamma
  rw [Real.norm_of_nonneg (mul_nonneg (density_nonneg N2 j u)
    (mul_nonneg (weight_nonneg N0 T) H.1))]
  have K:=mul_le_mul_of_nonneg_left H.2 (show 0 ≤ stateDensity j u*modeWeight n t by
    exact mul_nonneg (density_nonneg N2 j u) (weight_nonneg N0 T))
  convert K using 1 <;> ring
lemma joint_int{N:ℕ}(N2:1<N){n:ℝ}(N0:0<n)(c:ℝ)(j:ℕ):
    Integrable (Function.uncurry (joint (N:=N) n c j)) (volume.prod halfLine):=by
  have H:=((first_int N2 j).const_mul (c^2/2)).mul_prod (gamma_int N0)
  apply H.mono' (by apply Measurable.aestronglyMeasurable;unfold Function.uncurry joint stateDensity modeIntegrand modeWeight radialArg;fun_prop)
  have T:∀ᵐt:ℝ ∂halfLine,0<t:=ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae T] with v V
  exact joint_bound N2 N0 c j v.1 V
def modeAverage{N:ℕ}(m:ℕ)(c:ℝ)(j:ℕ):ℝ:=
  ∫u:SU N,stateDensity j u*curvature m (radialArg c j u)
theorem mode_fubini{N:ℕ}(N2:1<N)(m:ℕ)(c:ℝ)(j:ℕ):
    modeAverage (N:=N) m c j=∫t,modeWeight (p m) t*loss (N:=N) (c*t) j ∂halfLine:=by
  unfold modeAverage
  simp_rw [curvature_fourier,←integral_const_mul]
  change (∫u:SU N,∫t,joint (p m) c j u t ∂halfLine)=_
  rw [integral_integral_swap (joint_int N2 (p_pos m) c j)]
  apply integral_congr_ae
  filter_upwards with t
  unfold joint modeIntegrand loss charTest radialArg
  simp_rw [show ∀u:SU N,stateDensity j u*(modeWeight (p m) t*
      (1-cos (c*sqrt (((j:ℝ)⁻¹)*‖u‖^2)*t)))=
      modeWeight (p m) t*(stateDensity j u*(1-cos ((c*t)*sqrt (((j:ℝ)⁻¹)*‖u‖^2)))) by intro;ring]
  rw [integral_const_mul]
#print axioms mode_fubini
end AdS5CFT4.Localization.LargeChargeRadial
