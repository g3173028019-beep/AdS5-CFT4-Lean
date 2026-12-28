import AdS5CFT4.Gauge.SphereShapeEulerKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Genuine dominated parameter differentiation of the original
Euler integrals, and UV convergence up to t=1. There is no formal
exchange of a possibly non-uniform power series at its endpoint. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Set Filter MeasureTheory
open scoped Topology

def mu:Measure ℝ:=volume.restrict (Ioo (0:ℝ) 1)
instance : IsFiniteMeasure mu:=⟨by simp [mu,Real.volume_Ioo]⟩
lemma ek_integrable {a t:ℝ}(ha:1/2≤a)(ht:t<1)(n:ℕ):
    Integrable (ek a n t) mu:=by
  let s:=max t 0
  have hs:s<1:=max_lt ht zero_lt_one
  apply (integrable_const ((1-s)^(-(a+(n:ℝ)))) : Integrable
      (fun _:ℝ=>(1-s)^(-(a+(n:ℝ)))) mu).mono' (ek_measurable a n t).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
  exact ek_local_bound ha (le_max_right _ _) hs (le_max_left _ _) n hu

theorem ef_jet {a t:ℝ}(ha:1/2≤a)(ht:t<1)(n:ℕ):
    HasDerivAt (ef a n) ((a+(n:ℝ))*ef a (n+1) t) t:=by
  let s:ℝ:=(max t 0+1)/2
  have hs:s<1:=by dsimp [s];linarith [max_lt ht zero_lt_one]
  have hp:0≤s:=by dsimp [s];linarith [le_max_right t 0]
  have hts:t<s:=by dsimp [s];linarith [le_max_left t 0,max_lt ht zero_lt_one]
  have N:Iio s∈𝓝 t:=Iio_mem_nhds hts
  have A:∀ᶠ v:ℝ in 𝓝 t,AEStronglyMeasurable (ek a n v) mu:=
    Eventually.of_forall fun v=>(ek_measurable a n v).aestronglyMeasurable
  have B:∀ᵐ u ∂mu,∀ v∈Iio s, ‖(a+(n:ℝ))*ek a (n+1) v u‖≤
      (a+(n:ℝ))*(1-s)^(-(a+((n+1:ℕ):ℝ))):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu v hv
    have C:=ek_local_bound ha hp hs (show v≤s from le_of_lt hv) (n+1) hu
    rw [norm_mul,Real.norm_eq_abs (a+(n:ℝ)),abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
    exact mul_le_mul_of_nonneg_left C (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have D:∀ᵐ u ∂mu,∀ v∈Iio s, HasDerivAt (fun t=>ek a n t u) ((a+(n:ℝ))*ek a (n+1) v u) v:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu v hv
    exact ek_jet a n (le_of_lt ((show v<s from hv).trans hs)) hu
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=mu) (x₀:=t)
      (F:=fun t=>ek a n t) (F':=fun t u=>(a+(n:ℝ))*ek a (n+1) t u) (s:=Iio s)
      (bound:=fun _=>(a+(n:ℝ))*(1-s)^(-(a+((n+1:ℕ):ℝ))))
      N A (ek_integrable ha ht n) ((ek_measurable a (n+1) t).const_mul _).aestronglyMeasurable
      B (integrable_const _) D
  unfold ef
  rw [←integral_const_mul]
  exact H.2

theorem ef_UV {a:ℝ}(ha:1/2≤a)(n:ℕ)(hn:n≤1):
    Tendsto (ef a n) (𝓝[<] (1:ℝ)) (𝓝 (ef a n 1)):=by
  have M:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),AEStronglyMeasurable (ek a n t) mu:=
    Eventually.of_forall fun t=>(ek_measurable a n t).aestronglyMeasurable
  have B:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),∀ᵐu ∂mu,‖ek a n t u‖≤(1:ℝ):=by
    filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ))] with t ht
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact ek_UV_bound ha (show t≤1 from le_of_lt ht) n hn hu
  have P:∀ᵐu ∂mu,Tendsto (fun t=>ek a n t u) (𝓝[<] (1:ℝ)) (𝓝 (ek a n 1 u)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact (ek_jet a n le_rfl hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_integral_filter_of_dominated_convergence (μ:=mu) (fun _=>1) M B (integrable_const _) P

lemma powerIntegral {r:ℝ}(hr:-1<r):(∫u in Ioo (0:ℝ) 1,u^r)=1/(r+1):=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr),one_rpow,zero_rpow (by linarith : r+1≠0),sub_zero]
lemma power_integrable {r:ℝ}(hr:0≤r):Integrable (fun u:ℝ=>u^r) mu:=by
  apply (integrable_const (1:ℝ) : Integrable (fun _:ℝ=>(1:ℝ)) mu).mono'
      (show Measurable (fun u:ℝ=>u^r) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hu.1 _)]
  exact rpow_le_one hu.1.le hu.2.le hr

theorem ef_UV_moments {a:ℝ}(ha:1/2≤a):
    ef a 0 1=1/((a+1/2)*(a+3/2)) ∧ ef a 1 1=1/(a+3/2):=by
  constructor
  · unfold ef
    have E:(∫u in Ioo (0:ℝ) 1,ek a 0 1 u)=
        ∫u in Ioo (0:ℝ) 1,(u^(a-1/2)-u^(a+1/2)):=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      rw [ek_endpoint a 0 hu]
      simp only [Nat.cast_zero,add_zero,sub_zero,rpow_one]
      have H:u^(a+1/2)=u^(a-1/2)*u:=by
        rw [show a+1/2=a-1/2+1 by ring,rpow_add hu.1,rpow_one]
      rw [H]
      ring
    rw [E]
    change (∫u,u^(a-1/2)-u^(a+1/2) ∂mu)=_
    rw [integral_sub (power_integrable (r:=a-1/2) (by linarith)) (power_integrable (r:=a+1/2) (by linarith))]
    change (∫u in Ioo (0:ℝ) 1,u^(a-1/2))-(∫u in Ioo (0:ℝ) 1,u^(a+1/2))=_
    rw [powerIntegral (by linarith),powerIntegral (by linarith)]
    rw [show a-1/2+1=a+1/2 by ring,show a+1/2+1=a+3/2 by ring]
    field_simp [show a+1/2≠0 by linarith,show a+3/2≠0 by linarith]
    ring
  · unfold ef
    have E:(∫u in Ioo (0:ℝ) 1,ek a 1 1 u)=∫u in Ioo (0:ℝ) 1,u^(a+1/2):=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      rw [ek_endpoint a 1 hu]
      simp only [Nat.cast_one,sub_self,rpow_zero,mul_one]
      congr 1;ring
    rw [E,powerIntegral (by linarith)]
    congr 1;ring

#print axioms ef_jet
#print axioms ef_UV
#print axioms ef_UV_moments
end AdS5CFT4.Gauge.SphereShape
