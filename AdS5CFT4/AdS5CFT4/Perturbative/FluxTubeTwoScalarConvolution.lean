import AdS5CFT4.Perturbative.FluxTubeTwoScalarPairFourier
/-! BSV III arXiv:1402.3307 Eq.(54), true leading twist-two
two-scalar singlet. Two independent rapidities and physical
(du dv)/(2π)^2 and factor 3π³ are retained explicitly.
The actual L1 Laplace/Fourier transformation yields a real
positive coordinate convolution for every real σ. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Filter Set

abbrev positiveRay:Measure ℝ:=volume.restrict (Ioi 0)

def twoScalarDensity(σ:ℝ)(p:ℝ×ℝ):ℂ:=
  (((3*π^3/(2*π)^2)*((p.1-p.2)*(Real.tanh (π*p.1)-Real.tanh (π*p.2)))/
    (((p.1-p.2)^2+1)*((p.1-p.2)^2+4)*cosh (π*p.1)*cosh (π*p.2)):ℝ):ℂ)*
      pairPhase σ p

def twoScalarCoefficient(σ:ℝ):ℂ:=∫p:ℝ×ℝ,twoScalarDensity σ p ∂pairMeasure

theorem source_density_eq(σ:ℝ)(p:ℝ×ℝ):
    twoScalarDensity σ p=(3*(π:ℂ))*(pairKernel (p.1-p.2):ℂ)*signedPair p*pairPhase σ p:=by
  unfold twoScalarDensity pairKernel signedPair tanhWeight bornWeight
  push_cast
  have A:((p.1-p.2:ℝ)^2+1)≠0:=by positivity
  have B:((p.1-p.2:ℝ)^2+4)≠0:=by positivity
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (cosh_pos (π*p.1)).ne',
    Complex.ofReal_ne_zero.mpr (cosh_pos (π*p.2)).ne',
    Complex.ofReal_ne_zero.mpr A,Complex.ofReal_ne_zero.mpr B]
  <;> ring

theorem laplaceDiff_cast_L1:Integrable (fun t:ℝ=>(laplaceDiff t:ℂ)) positiveRay:=
  laplaceDiff_L1.ofReal

def mixedPair(σ:ℝ)(x:ℝ×(ℝ×ℝ)):ℂ:=
  (laplaceDiff x.1:ℂ)*(signedPair x.2*pairPhase σ x.2*
    (sin ((x.2.1-x.2.2)*x.1):ℂ))

theorem mixedPair_L1(σ:ℝ):Integrable (mixedPair σ) (positiveRay.prod pairMeasure):=by
  apply (laplaceDiff_cast_L1.norm.mul_prod signedPair_L1.norm).mono'
  · unfold mixedPair laplaceDiff signedPair tanhWeight bornWeight pairPhase wave
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    fun_prop
  · filter_upwards with x
    unfold mixedPair
    simp only [norm_mul,pairPhase,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have H:=abs_sin_le_one ((x.2.1-x.2.2)*x.1)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) H) (abs_nonneg _)

theorem twoScalar_fubini(σ:ℝ):
    twoScalarCoefficient σ=(π:ℂ)*(∫ t in Ioi (0:ℝ),(laplaceDiff t:ℂ)*sineAmp σ t):=by
  unfold twoScalarCoefficient
  simp_rw [source_density_eq,actual_pair_kernel]
  have H(p:ℝ×ℝ):(3*(π:ℂ))*((1/3*(∫t in Ioi (0:ℝ),laplaceDiff t*sin ((p.1-p.2)*t)) :ℝ):ℂ)*
      signedPair p*pairPhase σ p=(π:ℂ)*(∫ t in Ioi (0:ℝ),mixedPair σ (t,p)):=by
    rw [Complex.ofReal_mul,integral_complex_ofReal.symm]
    push_cast
    unfold mixedPair
    have E:(fun t:ℝ=>(laplaceDiff t:ℂ)*(signedPair p*pairPhase σ p*(sin ((p.1-p.2)*t):ℂ)))=
      fun t=>signedPair p*pairPhase σ p*((laplaceDiff t:ℂ)*(sin ((p.1-p.2)*t):ℂ)):=by funext t;ring
    rw [E,integral_const_mul]
    push_cast
    ring
  simp_rw [H,integral_const_mul]
  have M:Integrable (Function.uncurry (fun t p=>mixedPair σ (t,p))) (positiveRay.prod pairMeasure):=
    mixedPair_L1 σ
  rw [←integral_integral_swap M]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  unfold sineAmp
  change (∫ p:ℝ×ℝ,(laplaceDiff t:ℂ)*(signedPair p*pairPhase σ p*
    (sin ((p.1-p.2)*t):ℂ)) ∂pairMeasure)=_
  rw [integral_const_mul]

def twoScalarConv(σ:ℝ):ℝ:=2*(∫ t in Ioi (0:ℝ),t*laplaceDiff t*profile (σ+t/2)*profile (σ-t/2))

theorem twoScalar_actual(σ:ℝ):twoScalarCoefficient σ=(twoScalarConv σ:ℂ):=by
  rw [twoScalar_fubini]
  simp_rw [sineAmp_value]
  unfold twoScalarConv
  push_cast
  rw [←integral_complex_ofReal,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  push_cast
  ring

#print axioms twoScalar_actual
end AdS5CFT4.Perturbative.FluxTube
