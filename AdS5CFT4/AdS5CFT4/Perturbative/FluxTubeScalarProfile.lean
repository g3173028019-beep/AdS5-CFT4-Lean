import AdS5CFT4.Perturbative.FluxTubeScalarKernel

/-! Real action of the measured one-loop light-ray Hamiltonian on the
tree-level scalar exchange profile, normalized as 1/(2 cosh σ).
Each of the two displacement directions is individually integrable,
without an antisymmetric principal-value prescription.

Tree profile and its selected NMHV collinear-OPE interpretation are
physical inputs of BSV arXiv:1306.2058. The logarithmic one-loop result
is obtained by evaluating this literal integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Set Filter
open scoped Topology

def profile(σ:ℝ):ℝ:=1/(2*cosh σ)
def profileDensity(σ t:ℝ):ℝ:=
    (exp (-|t|)*profile σ-profile (σ+t))/sinh |t|
def logistic(a t:ℝ):ℝ:=2/(1+a*exp (2*t))

theorem profile_exp(σ:ℝ):profile σ=exp σ/(1+exp (2*σ)):=by
  unfold profile;rw [cosh_eq,exp_neg,show 2*σ=σ+σ by ring,exp_add]
  field_simp [(exp_pos _).ne',show 1+exp σ*exp σ≠0 by positivity]
  <;>ring

theorem profile_positive(σ:ℝ):0<profile σ:=by rw [profile_exp];positivity

theorem actual_positive_displacement(σ:ℝ){t:ℝ}(T:0<t):
    profileDensity σ t= -profile σ*logistic (exp (2*σ)) t:=by
  unfold profileDensity
  rw [abs_of_pos T,profile_exp σ,profile_exp (σ+t),exp_add,
    show 2*(σ+t)=2*σ+2*t by ring,exp_add,sinh_eq,exp_neg]
  unfold logistic
  rw [show exp (2*t)=exp t*exp t by rw [show 2*t=t+t by ring,exp_add]]
  have Q:0<exp t:=exp_pos _
  have E:1<exp t:=one_lt_exp_iff.mpr T
  have S:exp t*exp t-1≠0:=by nlinarith [sq_nonneg (exp t-1)]
  field_simp [Q.ne',S,show exp t-1≠0 by linarith,
    show 1+exp (2*σ)≠0 by positivity,show 1+exp (2*σ)*(exp t*exp t)≠0 by positivity]
  <;>ring_nf
  <;>field_simp [show -1+exp t^2≠0 by nlinarith [sq_nonneg (exp t-1)]]
  <;>ring

theorem profile_even(σ:ℝ):profile (-σ)=profile σ:=by simp [profile,cosh_neg]

theorem profile_reflect(σ t:ℝ):profileDensity σ (-t)=profileDensity (-σ) t:=by
  unfold profileDensity
  rw [abs_neg,profile_even,show -σ+t=-(σ+ -t) by ring,profile_even]

theorem logistic_integral {a:ℝ}(A:0<a):
    (∫t in Ioi (0:ℝ),logistic a t)=log (1+1/a):=by
  let P:ℝ→ℝ:=fun t=> -log (1+exp (-2*t)/a)
  have J(t:ℝ):HasDerivAt P (logistic a t) t:=by
    have X:=(((hasDerivAt_id t).const_mul (-2)).exp.div_const a).const_add 1
    apply (X.log (by dsimp;positivity)).neg.congr_deriv
    change -(exp (-2*t)*(-2*1)/a/(1+exp (-2*t)/a))=logistic a t
    unfold logistic
    rw [show -2*t=-(2*t) by ring,exp_neg]
    field_simp [A.ne',(exp_pos _).ne',show 1+a*exp (2*t)≠0 by positivity]
    <;>ring
  have K:Tendsto (fun t:ℝ=>2*t) atTop atTop:=tendsto_id.const_mul_atTop (by norm_num)
  have E:Tendsto (fun t:ℝ=>exp (-2*t)/a) atTop (𝓝 (0/a)):=by
    simpa only [Function.comp_def,neg_mul] using (tendsto_exp_neg_atTop_nhds_zero.comp K).div_const a
  have R:Tendsto P atTop (𝓝 0):=by
    have F:=(E.const_add 1).log (by simp)
    simpa [P] using F.neg
  have M:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun t _=>J t)
    (fun t _=>by unfold logistic;positivity) R
  simpa [P] using M

theorem logistic_L1 {a:ℝ}(A:0<a):IntegrableOn (logistic a) (Ioi (0:ℝ)):=by
  apply Integrable.of_integral_ne_zero
  rw [logistic_integral A]
  exact (log_pos (lt_add_of_pos_right 1 (one_div_pos.mpr A))).ne'

theorem profile_positive_L1(σ:ℝ):IntegrableOn (profileDensity σ) (Ioi (0:ℝ)):=by
  apply ((logistic_L1 (exp_pos (2*σ))).const_mul (-profile σ)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  exact (actual_positive_displacement σ T).symm

theorem profile_L1(σ:ℝ):Integrable (profileDensity σ):=by
  have A:IntegrableOn (profileDensity σ) (Iio (0:ℝ)):=by
    have E:IntegrableOn (fun t:ℝ=>profileDensity (-σ) (-t)) (Iio (-(0:ℝ))):=
      IntegrableOn.comp_neg_Iio (profile_positive_L1 (-σ))
    simpa only [profile_reflect,neg_neg,neg_zero] using E
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  exact ⟨Iff.mpr integrableOn_Iic_iff_integrableOn_Iio A,profile_positive_L1 σ⟩

theorem positive_profile_integral(σ:ℝ):
    (∫t in Ioi (0:ℝ),profileDensity σ t)=
      -profile σ*log (1+exp (-2*σ)):=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t T=>actual_positive_displacement σ T),
    integral_const_mul,logistic_integral (exp_pos _)]
  rw [one_div,←exp_neg];ring_nf

theorem profile_log(σ:ℝ):
    log (1+exp (-2*σ))+log (1+exp (2*σ))=2*log (2*cosh σ):=by
  rw [←log_mul (by positivity) (by positivity),show 2*log (2*cosh σ)=log ((2*cosh σ)^2) by rw [log_pow];norm_num]
  congr 1
  rw [cosh_eq,show -2*σ=(-σ)+(-σ) by ring,show 2*σ=σ+σ by ring,exp_add,exp_add]
  have E:exp σ*exp (-σ)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  calc
    _=2+(exp σ)^2+(exp (-σ))^2:=by
      calc
        _=1+(exp (-σ))^2+(exp σ)^2+(exp σ*exp (-σ))^2:=by ring
        _=_:=by rw [E];ring
    _=_:=by nlinarith only [E]

theorem profile_measure(σ:ℝ):(∫t:ℝ,profileDensity σ t)=
    -2*profile σ*log (2*cosh σ):=by
  have E:(∫t in Iic (0:ℝ),profileDensity σ t)=∫t in Ioi (0:ℝ),profileDensity (-σ) t:=by
    simpa only [profile_reflect,neg_zero] using (integral_comp_neg_Ioi 0 (profileDensity σ)).symm
  rw [←intervalIntegral.integral_Iic_add_Ioi (b:=0) (profile_L1 σ).integrableOn
      (profile_positive_L1 σ),E,positive_profile_integral,positive_profile_integral,profile_even]
  rw [show -2*(-σ)=2*σ by ring,←mul_add,add_comm (log (1+exp (2*σ))),profile_log];ring

theorem actual_scalar_profile(g σ:ℝ):
    H g (fun t=>(profile t:ℂ)) σ=(-4*g^2*profile σ*log (2*cosh σ):ℝ):=by
  unfold H
  have E:(fun t:ℝ=>((exp (-|t|):ℂ)*(profile σ:ℂ)-(profile (σ+t):ℂ))/(sinh |t|:ℂ))=
      fun t=>(profileDensity σ t:ℂ):=by
    funext t;unfold profileDensity;push_cast;rfl
  rw [E,integral_complex_ofReal,profile_measure]
  push_cast;ring

#print axioms profile_L1
#print axioms actual_scalar_profile
end AdS5CFT4.Perturbative.FluxTube
