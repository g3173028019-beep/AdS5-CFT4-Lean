import AdS5CFT4.Perturbative.QSCOmegaCutPoisson
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual local subtraction for the regular Cauchy
half-sum. A source locally Lipschitz at the interior
point and bounded on the compact cut has integrable
subtracted pole. Here use the explicit quantitative
point-relative Lipschitz inequality on that cut, and
prove the true DCT, not a formal PV assignment. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def regKernel(e x y:ℝ):ℝ:=(x-y)/((x-y)^2+e^2)

theorem regKernel_cont(e x:ℝ)(E:0<e):Continuous (regKernel e x):=by
  unfold regKernel
  exact (continuous_const.sub continuous_id).div
    (((continuous_const.sub continuous_id).pow 2).add continuous_const)
    (fun y=>(add_pos_of_nonneg_of_pos (sq_nonneg (x-y)) (sq_pos_of_pos E)).ne')

/-- The finite-cut subtraction majorant is independent of ε. -/
theorem pv_residual_bound(f:ℝ→ℂ)(x y M e:ℝ)(M0:0≤M)(E:0<e)
    (H:‖f y-f x‖≤M*|y-x|):‖(f y-f x)*(regKernel e x y:ℂ)‖≤M:=by
  have D:0<(x-y)^2+e^2:=by positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  unfold regKernel
  rw [abs_div,abs_of_pos D]
  calc
    _≤(M*|y-x|)*(|x-y|/((x-y)^2+e^2)):=mul_le_mul_of_nonneg_right H (by positivity)
    _=M*((x-y)^2/((x-y)^2+e^2)):=by
      rw [abs_sub_comm y x]
      calc
        _=M*((|x-y| * |x-y|)/((x-y)^2+e^2)):=by ring
        _=_:=by rw [abs_mul_abs_self,sq]
    _≤M*1:=mul_le_mul_of_nonneg_left ((div_le_one D).mpr (le_add_of_nonneg_right (sq_nonneg e))) M0
    _=_:=mul_one M

theorem pv_pointwise(f:ℝ→ℂ)(x y:ℝ):
    Tendsto (fun e:ℝ=>(f y-f x)*(regKernel e x y:ℂ)) (𝓝[>] 0)
      (𝓝 ((f y-f x)/((x:ℂ)-(y:ℂ)))):=by
  by_cases Y:y=x
  · subst y
    simp
  · have N:x-y≠0:=sub_ne_zero.mpr (Ne.symm Y)
    have D:ContinuousAt (fun e:ℝ=>(x-y)^2+e^2) 0:=by fun_prop
    have A:ContinuousAt (fun e:ℝ=>(x-y)/((x-y)^2+e^2)) 0:=
      ContinuousAt.div (f:=fun _:ℝ=>x-y) (g:=fun e:ℝ=>(x-y)^2+e^2)
        continuousAt_const D (by simpa using pow_ne_zero 2 N)
    have B:Tendsto (fun e:ℝ=>regKernel e x y) (𝓝[>] 0) (𝓝 ((x-y)⁻¹)):=by
      unfold regKernel
      have H:=A.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      have L:(x-y)/((x-y)^2+0^2)=(x-y)⁻¹:=by field_simp [N];ring
      rw [L] at H
      exact H
    have C:=B.ofReal.const_mul (f y-f x)
    simpa only [Complex.ofReal_inv,Complex.ofReal_sub,←div_eq_mul_inv] using C

theorem pv_residual_limit(a b x M:ℝ)(f:ℝ→ℂ)(F:ContinuousOn f (Icc a b))(M0:0≤M)
    (H:∀y∈Icc a b,‖f y-f x‖≤M*|y-x|):
    Tendsto (fun e:ℝ=>∫y in Icc a b,(f y-f x)*(regKernel e x y:ℂ))
      (𝓝[>] 0) (𝓝 (∫y in Icc a b,(f y-f x)/((x:ℂ)-(y:ℂ)))):=by
  let μ:=volume.restrict (Icc a b)
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun _=>M)
  · filter_upwards [self_mem_nhdsWithin] with e E
    have C:Continuous (fun y:ℝ=>(regKernel e x y:ℂ)):=Complex.continuous_ofReal.comp (regKernel_cont e x E)
    have K:ContinuousOn (fun y=>(f y-f x)*(regKernel e x y:ℂ)) (Icc a b):=
      ((F.sub continuous_const.continuousOn).mul C.continuousOn)
    exact K.integrableOn_Icc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e E
    filter_upwards [ae_restrict_mem (s:=Icc a b) measurableSet_Icc] with y Y
    exact pv_residual_bound f x y M e M0 E (H y Y)
  · exact integrable_const _
  · filter_upwards with y
    exact pv_pointwise f x y

#print axioms pv_residual_limit
end AdS5CFT4.Perturbative.QSC.Omega
