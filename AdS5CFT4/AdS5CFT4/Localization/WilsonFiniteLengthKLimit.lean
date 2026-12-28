import AdS5CFT4.Localization.WilsonFiniteLengthElliptic
/-! The exact log 4 constant in the actual nearly singular complete
elliptic period, by an elementary subtraction and true DCT. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

lemma q_cont_d(t:ℝ):Continuous (fun d=>q d t):=by unfold q;fun_prop
lemma q_cont_t(d:ℝ):Continuous (q d):=by unfold q;fun_prop
lemma r_cont_d(t:ℝ):Continuous (fun d=>r d t):=by unfold r;fun_prop
lemma r_cont_t(d:ℝ):Continuous (r d):=by unfold r;fun_prop

lemma pos_small : ∀ᶠ d:ℝ in posZero, 0<d ∧ d≤1:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1))] with d D U
  exact ⟨D,U.le⟩

lemma split_integral{d:ℝ}(D:0<d):
    K d=Real.arsinh ((Real.sqrt d)⁻¹)+∫t in (0:ℝ)..π/2,A d t+B d t:=by
  have CQ:Continuous (fun t=>Real.sqrt (q d t)):=Real.continuous_sqrt.comp (q_cont_t d)
  have Q(t:ℝ):Real.sqrt (q d t)≠0:=(Real.sqrt_pos.2 (q_pos D t)).ne'
  have CR:Continuous (fun t=>Real.sqrt (r d t)):=Real.continuous_sqrt.comp (r_cont_t d)
  have R(t:ℝ):Real.sqrt (r d t)≠0:=(Real.sqrt_pos.2 (r_pos D t)).ne'
  have U:Continuous (base d):=Real.continuous_cos.div CR R
  have V:Continuous (A d):=(continuous_const.sub Real.continuous_cos).div CQ Q
  have W:Continuous (B d):=Real.continuous_cos.mul ((CQ.inv₀ Q).sub (CR.inv₀ R))
  unfold K
  simp_rw [split D,add_assoc]
  have X:IntervalIntegrable (fun t:ℝ=>A d t+B d t) volume 0 (π/2):=(V.add W).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (U.intervalIntegrable (0:ℝ) (π/2)) X,base_integral D]

lemma AB_point{t:ℝ}(T:t∈Ioc 0 (π/2)):
    Tendsto (fun d=>A d t+B d t) posZero (𝓝 (A0 t)):=by
  have S:0<Real.sin t:=Real.sin_pos_of_pos_of_lt_pi T.1 (T.2.trans_lt (by linarith [Real.pi_pos]))
  have H:ContinuousAt (fun d=>Real.sqrt (q d t)) 0:=(Real.continuous_sqrt.comp (q_cont_d t)).continuousAt
  have J:ContinuousAt (fun d=>Real.sqrt (r d t)) 0:=(Real.continuous_sqrt.comp (r_cont_d t)).continuousAt
  have Q:Real.sqrt (q 0 t)=Real.sin t:=by simp [q,Real.sqrt_sq S.le]
  have R:Real.sqrt (r 0 t)=Real.sin t:=by simp [r,Real.sqrt_sq S.le]
  have C:ContinuousAt (fun d=>A d t+B d t) 0:=by
    apply ContinuousAt.add
    · exact continuousAt_const.div H (by rw [Q];exact S.ne')
    · exact continuousAt_const.mul ((H.inv₀ (by rw [Q];exact S.ne')).sub (J.inv₀ (by rw [R];exact S.ne')))
  have H':Tendsto (fun d=>A d t+B d t) posZero (𝓝 (A 0 t+B 0 t)):=C.tendsto.mono_left nhdsWithin_le_nhds
  have Z:A 0 t+B 0 t=A0 t:=by
    unfold A B A0
    rw [Q,R,sub_self,mul_zero,add_zero]
    have C:0≤Real.cos t:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [T.1,Real.pi_pos],T.2⟩
    field_simp [S.ne',show 1+Real.cos t≠0 by positivity]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rwa [Z] at H'

lemma A0_bound{t:ℝ}(T:t∈Ioc 0 (π/2)):0≤A0 t ∧ A0 t≤1:=by
  have S:0≤Real.sin t:=(Real.sin_pos_of_pos_of_lt_pi T.1 (T.2.trans_lt (by linarith [Real.pi_pos]))).le
  have C:0≤Real.cos t:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [T.1,Real.pi_pos],T.2⟩
  unfold A0
  constructor
  · positivity
  apply (div_le_one (by positivity)).2
  linarith [Real.sin_le_one t]

lemma A0_integral:(∫t in (0:ℝ)..π/2,A0 t)=Real.log 2:=by
  have Q(t:ℝ)(T:t∈uIcc (0:ℝ) (π/2)):0<1+Real.cos t:=by
    rw [uIcc_of_le (by positivity : (0:ℝ)≤π/2)] at T
    have C:0≤Real.cos t:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [T.1,Real.pi_pos],T.2⟩
    positivity
  have H(t:ℝ)(T:t∈uIcc (0:ℝ) (π/2)):HasDerivAt (fun t=> -Real.log (1+Real.cos t)) (A0 t) t:=by
    have J:=(((Real.hasDerivAt_cos t).const_add 1).log (Q t T).ne').neg
    convert J using 1
    unfold A0
    ring
  have C:ContinuousOn A0 (uIcc (0:ℝ) (π/2)):=Real.continuous_sin.continuousOn.div ((continuous_const.add Real.continuous_cos).continuousOn) (fun t T=>(Q t T).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H C.intervalIntegrable]
  norm_num

lemma AB_limit:
    Tendsto (fun d:ℝ=>∫t in (0:ℝ)..π/2,A d t+B d t) posZero (𝓝 (Real.log 2)):=by
  rw [←A0_integral]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤π/2)]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _:ℝ=>2)
  · filter_upwards [pos_small] with d D
    have H:Measurable (fun t=>A d t+B d t):=by unfold A B q r;fun_prop
    exact H.aestronglyMeasurable
  · filter_upwards [pos_small] with d D
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    have U:=A_bound D.1 T
    have V:=B_bound D.1 D.2 T
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg U.1 V.1)]
    linarith [(A0_bound T).2,Real.sin_le_one t]
  · exact integrableOn_const (by simp [Real.volume_Ioc])
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t T
    exact AB_point T

lemma base_log{d:ℝ}(D:0<d):
    Real.arsinh ((Real.sqrt d)⁻¹)+Real.log d/2=Real.log (1+Real.sqrt (1+d)):=by
  have Q:0<Real.sqrt d:=Real.sqrt_pos.2 D
  have J:Real.sqrt (1+(Real.sqrt d)⁻¹^2)=Real.sqrt (1+d)/Real.sqrt d:=by
    rw [←Real.sqrt_div (by positivity),inv_pow,Real.sq_sqrt D.le]
    congr 1
    field_simp [D.ne']
    <;>ring
  unfold Real.arsinh
  rw [J,show (Real.sqrt d)⁻¹+Real.sqrt (1+d)/Real.sqrt d=(1+Real.sqrt (1+d))/Real.sqrt d by ring,
    Real.log_div (by positivity) Q.ne',Real.log_sqrt D.le]
  ring

theorem K_log_limit:
    Tendsto (fun d:ℝ=>K d+Real.log d/2) posZero (𝓝 (Real.log 4)):=by
  have C:ContinuousAt (fun d:ℝ=>Real.log (1+Real.sqrt (1+d))) 0:=
    ((continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).continuousAt.log (by norm_num))
  have L:Tendsto (fun d:ℝ=>Real.log (1+Real.sqrt (1+d))) posZero (𝓝 (Real.log (1+Real.sqrt (1+0)))):=C.tendsto.mono_left nhdsWithin_le_nhds
  have H:=L.add AB_limit
  change Tendsto _ posZero (𝓝 (Real.log (1+Real.sqrt (1+0))+Real.log 2)) at H
  simp only [add_zero,Real.sqrt_one] at H
  norm_num at H
  rw [←Real.log_mul (by norm_num: (2:ℝ)≠0) (by norm_num: (2:ℝ)≠0)] at H
  norm_num at H
  apply H.congr'
  filter_upwards [pos_small] with d D
  rw [split_integral D.1,←base_log D.1]
  ring

#print axioms K_log_limit
end AdS5CFT4.Localization.WilsonFiniteLength
