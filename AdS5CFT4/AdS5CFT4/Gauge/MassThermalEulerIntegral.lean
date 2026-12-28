import AdS5CFT4.Gauge.MassThermalEulerKernel
/-! Dominated differentiation for regular Gauss kernel.
Local majorant is an actual beta weight; endpoint a<1/2 employs the
sharper beta weight. The parameter integrals and both horizon and
non-BF UV values are actual, not formal sums. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology

lemma kernel_integrable {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t<1)(n:ℕ):
    Integrable (kernel a n t) mu:=by
  let s:=max t 0
  have hs:s<1:=max_lt ht zero_lt_one
  apply ((betaWeight_integrable ha (sub_pos.mpr ha1)).const_mul
    ((1-s)^(-(a+(n:ℝ))))).mono' (kernel_measurable a n t).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
  exact kernel_local_bound ha (le_max_right _ _) hs (le_max_left _ _) n hu

theorem integralMode_jet {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t<1)(n:ℕ):
    HasDerivAt (integralMode a n) ((a+(n:ℝ))*integralMode a (n+1) t) t:=by
  let s:ℝ:=(max t 0+1)/2
  have hs:s<1:=by dsimp [s];linarith [max_lt ht zero_lt_one]
  have hp:0≤s:=by dsimp [s];linarith [le_max_right t 0]
  have hts:t<s:=by dsimp [s];linarith [le_max_left t 0,max_lt ht zero_lt_one]
  have N:Iio s∈𝓝 t:=Iio_mem_nhds hts
  have A:∀ᶠ v:ℝ in 𝓝 t,AEStronglyMeasurable (kernel a n v) mu:=
    Eventually.of_forall fun v=>(kernel_measurable a n v).aestronglyMeasurable
  let M:ℝ:=(a+(n:ℝ))*(1-s)^(-(a+((n+1:ℕ):ℝ)))
  have B:∀ᵐ u ∂mu,∀ v∈Iio s, ‖(a+(n:ℝ))*kernel a (n+1) v u‖≤M*betaWeight a (1-a) u:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu v hv
    have C:=kernel_local_bound ha hp hs (show v≤s from le_of_lt hv) (n+1) hu
    rw [norm_mul,Real.norm_eq_abs (a+(n:ℝ)),abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
    unfold M
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left C (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have D:∀ᵐ u ∂mu,∀ v∈Iio s, HasDerivAt (fun t=>kernel a n t u) ((a+(n:ℝ))*kernel a (n+1) v u) v:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu v hv
    exact kernel_jet a n (le_of_lt ((show v<s from hv).trans hs)) hu
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=mu) (x₀:=t)
      (F:=fun t=>kernel a n t) (F':=fun t u=>(a+(n:ℝ))*kernel a (n+1) t u) (s:=Iio s)
      (bound:=fun u=>M*betaWeight a (1-a) u)
      N A (kernel_integrable ha ha1 ht n) ((kernel_measurable a (n+1) t).const_mul _).aestronglyMeasurable
      B ((betaWeight_integrable ha (sub_pos.mpr ha1)).const_mul M) D
  unfold integralMode
  rw [←integral_const_mul]
  exact H.2

def normBeta(a:ℝ):ℝ:=Gamma a*Gamma (1-a)
def gauss(a t:ℝ):ℝ:=integralMode a 0 t/normBeta a
def gaussPrime(a t:ℝ):ℝ:=a*integralMode a 1 t/normBeta a
def gaussSecond(a t:ℝ):ℝ:=a*(a+1)*integralMode a 2 t/normBeta a
theorem normBeta_pos {a:ℝ}(ha:0<a)(ha1:a<1):0<normBeta a:=by
  exact mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos (sub_pos.mpr ha1))
theorem gauss_jet {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t<1):HasDerivAt (gauss a) (gaussPrime a t) t:=by
  unfold gauss gaussPrime
  simpa using (integralMode_jet ha ha1 ht 0).div_const (normBeta a)
theorem gauss_prime_jet {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t<1):HasDerivAt (gaussPrime a) (gaussSecond a t) t:=by
  unfold gaussPrime gaussSecond
  apply (((integralMode_jet ha ha1 ht 1).const_mul a).div_const (normBeta a)).congr_deriv
  norm_num;ring
theorem true_regular_H {a:ℝ}(ha:0<a)(ha1:a<1):gauss a 0=1:=by
  have E:integralMode a 0 0=∫u,betaWeight a (1-a) u ∂mu:=by
    unfold integralMode
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    unfold kernel betaWeight
    simp only [Nat.cast_zero,add_zero,zero_mul,sub_zero,one_rpow,mul_one]
    rw [show 1-a-1= -a by ring]
  rw [gauss,E,betaWeight_eval ha (sub_pos.mpr ha1),show a+(1-a)=1 by ring,Gamma_one,div_one]
  exact div_self (normBeta_pos ha ha1).ne'
theorem integralMode_UV {a:ℝ}(ha:0<a)(ha2:a<1/2):
    Tendsto (integralMode a 0) (𝓝[<] (1:ℝ)) (𝓝 (integralMode a 0 1)):=by
  have M:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),AEStronglyMeasurable (kernel a 0 t) mu:=
    Eventually.of_forall fun t=>(kernel_measurable a 0 t).aestronglyMeasurable
  have B:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),∀ᵐu ∂mu,‖kernel a 0 t u‖≤betaWeight a (1-2*a) u:=by
    filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ))] with t ht
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact kernel_UV_bound ha (show t≤1 from le_of_lt ht) hu
  have P:∀ᵐu ∂mu,Tendsto (fun t=>kernel a 0 t u) (𝓝[<] (1:ℝ)) (𝓝 (kernel a 0 1 u)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact (kernel_jet a 0 le_rfl hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_integral_filter_of_dominated_convergence (μ:=mu) (betaWeight a (1-2*a)) M B
    (betaWeight_integrable ha (by linarith)) P
theorem true_source_UV {a:ℝ}(ha:0<a)(ha2:a<1/2):
    Tendsto (gauss a) (𝓝[<] (1:ℝ)) (𝓝 (Gamma (1-2*a)/Gamma (1-a)^2)):=by
  have E:integralMode a 0 1=∫u,betaWeight a (1-2*a) u ∂mu:=by
    unfold integralMode
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact kernel_endpoint a hu
  unfold gauss normBeta
  have L:=(integralMode_UV ha ha2).div_const (normBeta a)
  rw [E,betaWeight_eval ha (by linarith:0<1-2*a),show a+(1-2*a)=1-a by ring,normBeta] at L
  have A:=Gamma_pos_of_pos ha
  have B:=Gamma_pos_of_pos (show 0<1-a by linarith)
  convert L using 1 <;>field_simp [A.ne',B.ne'] <;>ring
#print axioms integralMode_jet
#print axioms true_regular_H
#print axioms true_source_UV
end AdS5CFT4.Gauge.MassThermal
