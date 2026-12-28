import AdS5CFT4.Localization.DefectBootstrapUniformGauss
import AdS5CFT4.Localization.DefectBootstrapPower
/-! Actual integrated-unity-threshold double pole, not the pointwise
long-block pole at fixed cross-ratio. The common endpoint estimate
controls the coupled Δ↓1, x↓0 limit. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

def throatWeight(x:ℝ):ℝ:=(1-x+x^2)/(1-x)*(1-2*x)
def throatFactor(Δ x:ℝ):ℝ:=throatWeight x*H Δ x

theorem throat_bounds{x:ℝ}(X:0<x)(Y:x<1/2):
    0 ≤ throatWeight x ∧ throatWeight x ≤ 1 ∧ 1-throatWeight x ≤ 4*x:=by
  have A:0<1-x:=by linarith
  have B:0 ≤ 1-2*x:=by linarith
  unfold throatWeight
  refine ⟨by positivity,?_,?_⟩
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ A).2
    have E:0 ≤ x^2*(3-2*x):=mul_nonneg (sq_nonneg _) (by linarith)
    have Z:0 ≤ x*(1-x)*(2-x):=by
      have P:0 ≤ 2-x:=by linarith
      positivity
    nlinarith only [Z,pow_nonneg X.le 3]
  · have E:1-(1-x+x^2)/(1-x)*(1-2*x)=(2*x-3*x^2+2*x^3)/(1-x):=by
      field_simp [A.ne'];ring
    rw [E]
    apply (div_le_iff₀ A).2
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith),mul_nonneg X.le A.le]

theorem factor_endpoint{Δ x:ℝ}(D:1<Δ)(U:Δ ≤ 2)(X:0<x)(Y:x<1/2):
    |throatFactor Δ x-1| ≤ 18*x:=by
  have W:=throat_bounds X Y
  have H:=H_endpoint_uniform D U X.le Y.le
  unfold throatFactor
  rw [show throatWeight x*DefectBootstrap.H Δ x-1=
      throatWeight x*(DefectBootstrap.H Δ x-1)+(throatWeight x-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg W.1,abs_of_nonneg H.1,abs_of_nonpos (sub_nonpos.mpr W.2.1)]
  have Z:throatWeight x*(DefectBootstrap.H Δ x-1) ≤ 14*x:=
    (mul_le_mul_of_nonneg_right W.2.1 H.1).trans (by simpa using H.2)
  linarith only [Z,W.2.2]

theorem actual_throat_density{Δ x:ℝ}(D:1<Δ)(X:0<x)(Y:x<1/2):
    -(Δ-1)^2*K1 Δ x=(Δ-1)*x^(Δ-2)*throatFactor Δ x:=by
  have N:Δ-1≠0:=by linarith
  have A:1-x≠0:=by linarith
  rw [K1_weight X (by linarith),K2_actual X,weight,throatFactor,throatWeight]
  have E:x^(Δ-1)=x^(Δ-2)*x:=by rw [show Δ-1=(Δ-2)+1 by ring,rpow_add X,rpow_one]
  rw [E]
  field_simp [N,A,X.ne'] <;>ring

theorem base_power{a:ℝ}(A:0<a):
    (∫x,x^(a-1) ∂μ)=(1/2:ℝ)^a/a:=by
  change (∫x in half,x^(a-1))=_
  unfold half
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    integral_rpow (Or.inl (by linarith:-1<a-1)),show a-1+1=a by ring,zero_rpow A.ne',sub_zero]

theorem pole_error{Δ:ℝ}(D:1<Δ)(U:Δ ≤ 2):
    |(Δ-1)^2*(-I1 Δ)-(1/2:ℝ)^(Δ-1)| ≤ 18*(Δ-1):=by
  have N:0<Δ-1:=by linarith
  have A:0<Δ:=by linarith
  have W:Integrable (fun x:ℝ↦x^(Δ-2)) μ:=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ)<1/2 by norm_num)).mpr (by linarith)
  have Z:Integrable (fun x:ℝ↦x^(Δ-1)) μ:=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ)<1/2 by norm_num)).mpr (by linarith)
  let g:=fun x:ℝ↦ -(Δ-1)^2*K1 Δ x-(Δ-1)*x^(Δ-2)
  have G:Integrable g μ:=((K1_int D).const_mul _).sub (W.const_mul _)
  have E:(∫x,g x ∂μ)=(Δ-1)^2*(-I1 Δ)-(1/2:ℝ)^(Δ-1):=by
    unfold g
    rw [integral_sub ((K1_int D).const_mul _) (W.const_mul _),integral_const_mul,integral_const_mul,
      show Δ-2=(Δ-1)-1 by ring,base_power N]
    unfold I1
    field_simp [N.ne'] <;>ring
  rw [←E]
  apply (abs_integral_le_integral_abs).trans
  calc
    _ ≤ ∫x,18*(Δ-1)*x^(Δ-1) ∂μ:=by
      apply integral_mono_ae G.abs (Z.const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
      unfold g
      rw [actual_throat_density D X.1 X.2,←mul_sub_one,abs_mul,abs_of_nonneg (mul_nonneg N.le (Real.rpow_nonneg X.1.le _))]
      calc
        _ ≤ ((Δ-1)*x^(Δ-2))*(18*x):=
          mul_le_mul_of_nonneg_left (factor_endpoint D U X.1 X.2) (mul_nonneg N.le (Real.rpow_nonneg X.1.le _))
        _=_:=by
          have H:x^(Δ-1)=x^(Δ-2)*x:=by rw [show Δ-1=Δ-2+1 by ring,rpow_add X.1,rpow_one]
          rw [H];ring
    _=18*(Δ-1)*((1/2:ℝ)^Δ/Δ):=by rw [integral_const_mul,base_power A]
    _ ≤ _:=by
      have M:(1/2:ℝ)^Δ ≤ 1:=rpow_le_one (by norm_num) (by norm_num) A.le
      have L:((1/2:ℝ)^Δ/Δ) ≤ 1:=(div_le_one A).2 (M.trans (by linarith))
      exact mul_le_of_le_one_right (by positivity) L

theorem actual_threshold:
    Tendsto (fun Δ:ℝ↦(Δ-1)^2*(-I1 Δ)) (𝓝[>] 1) (𝓝 1):=by
  have A:Tendsto (fun Δ:ℝ↦(1/2:ℝ)^(Δ-1)) (𝓝[>] 1) (𝓝 1):=by
    have C:Continuous (fun Δ:ℝ↦(1/2:ℝ)^(Δ-1)):=(Real.continuous_const_rpow (by norm_num : (1/2:ℝ)≠0)).comp (continuous_id.sub continuous_const)
    simpa using (C.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
  have B:Tendsto (fun Δ:ℝ↦18*(Δ-1)) (𝓝[>] 1) (𝓝 0):=by
    have C:Continuous (fun Δ:ℝ↦18*(Δ-1)):=continuous_const.mul (continuous_id.sub continuous_const)
    simpa using (C.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
  have Z:Tendsto (fun Δ:ℝ↦(Δ-1)^2*(-I1 Δ)-(1/2:ℝ)^(Δ-1)) (𝓝[>] 1) (𝓝 0):=by
    apply squeeze_zero_norm' ?_ B
    filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with Δ D
    simpa [Real.norm_eq_abs] using pole_error D.1 D.2.le
  convert Z.add A using 1 <;>simp <;>ring

#print axioms pole_error
#print axioms actual_threshold
end AdS5CFT4.Localization.DefectBootstrap
