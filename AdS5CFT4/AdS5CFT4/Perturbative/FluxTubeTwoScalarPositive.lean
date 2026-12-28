import AdS5CFT4.Perturbative.FluxTubeTwoScalarConvolution
import AdS5CFT4.Perturbative.FluxTubeTwoScalarCenterPeriods
/-! Original rapidity integral, true positive coordinate integral
and its finite central evaluation (not a numerical fit). -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Filter Set

theorem pairKernel_abs_bound(d:ℝ):|pairKernel d|≤1/4:=by
  have A:|d|≤d^2+1:=by nlinarith [sq_abs d,sq_nonneg (|d|-1)]
  unfold pairKernel
  rw [abs_div,abs_of_nonneg (show 0≤(d^2+1)*(d^2+4) by positivity),div_mul_eq_div_div]
  calc
    _≤((d^2+1)/(d^2+1))/(d^2+4):=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right A (by positivity)) (by positivity)
    _=1/(d^2+4):=by rw [div_self (by positivity)]
    _≤_:=one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg d])

theorem original_twoScalar_L1(σ:ℝ):Integrable (twoScalarDensity σ) pairMeasure:=by
  apply (signedPair_L1.norm.const_mul (3*π/4)).mono'
  · unfold twoScalarDensity pairPhase wave
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    fun_prop
  · filter_upwards with p
    rw [source_density_eq,norm_mul,norm_mul,norm_mul,pairPhase,wave_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    have H:‖(3*(π:ℂ))‖=3*π:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos];norm_num
    rw [H]
    calc
      _≤(3*π*(1/4))*‖signedPair p‖:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pairKernel_abs_bound _) (by positivity)) (norm_nonneg _)
      _=_:=by ring

theorem profile_bound(s:ℝ):profile s≤1/2:=by
  unfold profile
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith [one_le_cosh s]

theorem convDensity_L1(σ:ℝ):
    IntegrableOn (fun t=>t*laplaceDiff t*profile (σ+t/2)*profile (σ-t/2)) (Ioi 0):=by
  apply ((expMoment_L1 1 (by norm_num)).const_mul (1/4:ℝ)).mono'
    (by unfold laplaceDiff profile;fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have A:0≤t:=ht.le
  have B:0≤laplaceDiff t:=laplaceDiff_nonneg A
  rw [Real.norm_of_nonneg (by positivity [profile_positive (σ+t/2),profile_positive (σ-t/2)])]
  have L:laplaceDiff t≤exp (-t):=sub_le_self _ (exp_pos _).le
  calc
    _≤t*exp (-t)*(1/2)*(1/2):=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left L A) (profile_bound _) (profile_positive _).le (by positivity))
        (profile_bound _) (profile_positive _).le (by positivity)
    _=_:=by unfold expMoment;ring

theorem twoScalarConv_nonneg(σ:ℝ):0≤twoScalarConv σ:=by
  unfold twoScalarConv
  apply mul_nonneg (by norm_num)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (mul_nonneg (mul_nonneg ht.le (laplaceDiff_nonneg ht.le))
    (profile_positive _).le) (profile_positive _).le

theorem center_profile_product(t:ℝ):
    profile (0+t/2)*profile (0-t/2)=exp (-t)/(1+exp (-t))^2:=by
  rw [zero_add,zero_sub,profile_even,profile_exp]
  rw [show 2*(t/2)=t by ring]
  rw [div_mul_div_comm,←exp_add,show t/2+t/2=t by ring]
  rw [exp_neg]
  field_simp [show 1+exp t≠0 by positivity,(exp_pos t).ne']
  ring

theorem center_density_eq(t:ℝ):
    t*laplaceDiff t*profile (0+t/2)*profile (0-t/2)=
      -expMoment 1 t+3*centerB t-2*centerC t:=by
  rw [mul_assoc (t*laplaceDiff t),center_profile_product]
  unfold laplaceDiff centerB centerC expMoment
  rw [show -2*t=-t+-t by ring,exp_add,neg_one_mul]
  field_simp [show 1+exp (-t)≠0 by positivity]
  ring

theorem centerB_L1:IntegrableOn centerB (Ioi 0):=by
  apply Integrable.of_integral_ne_zero
  rw [centerB_integral]
  positivity

theorem twoScalar_center:
    twoScalarCoefficient 0=((π^2/2-2-4*log 2:ℝ):ℂ):=by
  rw [twoScalar_actual]
  congr 1
  unfold twoScalarConv
  simp_rw [center_density_eq]
  have A:IntegrableOn (fun t=> -expMoment 1 t) (Ioi 0):=(expMoment_L1 1 (by norm_num)).neg
  have B:IntegrableOn (fun t=>3*centerB t) (Ioi 0):=centerB_L1.const_mul 3
  have C:IntegrableOn (fun t=>2*centerC t) (Ioi 0):=centerC_L1.const_mul 2
  have AB:IntegrableOn (fun t=> -expMoment 1 t+3*centerB t) (Ioi 0):=A.add B
  rw [integral_sub AB C,integral_add A B,integral_neg,integral_const_mul,integral_const_mul,
    expMoment_integral 1 (by norm_num),centerB_integral,centerC_integral]
  ring

#print axioms original_twoScalar_L1
#print axioms twoScalar_center
end AdS5CFT4.Perturbative.FluxTube
