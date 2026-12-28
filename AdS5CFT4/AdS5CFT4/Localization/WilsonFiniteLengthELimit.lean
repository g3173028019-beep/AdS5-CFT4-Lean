import AdS5CFT4.Localization.WilsonFiniteLengthKLimit
/-! Regular E period, actual first parameter derivative
under the integral and no formal differentiating of K asymptotics. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

def eJet(d t:ℝ):ℝ:=Real.cos t^2/(2*Real.sqrt (q d t))

lemma eJet_actual{d:ℝ}(D:0<d)(t:ℝ):
    HasDerivAt (fun z:ℝ=>Real.sqrt (q z t)) (eJet d t) d:=by
  have H:HasDerivAt (fun z:ℝ=>q z t) (Real.cos t^2) d:=by
    unfold q
    simpa only [one_mul] using ((hasDerivAt_id' d).mul_const (Real.cos t^2)).const_add (Real.sin t^2)
  have J:=H.sqrt (q_pos D t).ne'
  convert J using 1
  unfold eJet
  ring

lemma eJet_bound{d z:ℝ}(D:0<d)(Z:z∈Icc (d/2) ((1+d)/2))(D1:d<1)(t:ℝ):
    ‖eJet z t‖≤(2*Real.sqrt (d/2))⁻¹:=by
  have P:0<d/2:=by positivity
  have Q:0<z:=P.trans_le Z.1
  have R:z≤1:=Z.2.trans (by linarith)
  have W:0<Real.sqrt (q z t):=Real.sqrt_pos.2 (q_pos Q t)
  have U:Real.sqrt (d/2)≤Real.sqrt (q z t):=Real.sqrt_le_sqrt (Z.1.trans (q_lower Q R t))
  have C:Real.cos t^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.sin t)]
  unfold eJet
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←one_div]
  calc
    _≤1/(2*Real.sqrt (q z t)):=div_le_div_of_nonneg_right C (by positivity)
    _≤_:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

lemma E_deriv_measure{d:ℝ}(D:0<d)(D1:d<1):
    HasDerivAt E (∫t in (0:ℝ)..π/2,eJet d t) d:=by
  let m:=volume.restrict (Ioc (0:ℝ) (π/2))
  have hF(z:ℝ):Measurable (fun t=>Real.sqrt (q z t)):=(Real.continuous_sqrt.comp (q_cont_t z)).measurable
  have hG(z:ℝ):Measurable (eJet z):=by unfold eJet q;fun_prop
  have hI:Integrable (fun t=>Real.sqrt (q d t)) m:=by
    change IntegrableOn _ (Ioc (0:ℝ) (π/2))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 ((Real.continuous_sqrt.comp (q_cont_t d)).intervalIntegrable _ _)
  have J:Integrable (fun _:ℝ=>(2*Real.sqrt (d/2))⁻¹) m:=integrableOn_const (by simp [m,Real.volume_Ioc])
  have BB:∀ᵐt ∂m,∀z∈Icc (d/2) ((1+d)/2), ‖eJet z t‖≤(2*Real.sqrt (d/2))⁻¹:=
    Eventually.of_forall (fun t z Z=>eJet_bound D Z D1 t)
  have DD:∀ᵐt ∂m,∀z∈Icc (d/2) ((1+d)/2), HasDerivAt (fun v=>Real.sqrt (q v t)) (eJet z t) z:=
    Eventually.of_forall (fun t z Z=>eJet_actual ((by positivity:0<d/2).trans_le Z.1) t)
  have H:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m)
      (Icc_mem_nhds (show d/2<d by linarith) (show d<(1+d)/2 by linarith))
      (Eventually.of_forall (fun z=>(hF z).aestronglyMeasurable)) hI
      (hG d).aestronglyMeasurable BB J DD).2
  unfold E
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤π/2)]
  exact H

lemma E_deriv{d:ℝ}(D:0<d)(D1:d<1):
    HasDerivAt E ((K d-E d)/(2*(1-d))) d:=by
  have Q(t:ℝ):0<Real.sqrt (q d t):=Real.sqrt_pos.2 (q_pos D t)
  have H(t:ℝ):eJet d t=((Real.sqrt (q d t))⁻¹-Real.sqrt (q d t))/(2*(1-d)):=by
    unfold eJet
    field_simp [(Q t).ne',show 1-d≠0 by linarith]
    have J:=Real.sq_sqrt (q_pos D t).le
    rw [J]
    unfold q
    nlinarith [Real.sin_sq_add_cos_sq t] 
  have U:Continuous (fun t=>(Real.sqrt (q d t))⁻¹):=(Real.continuous_sqrt.comp (q_cont_t d)).inv₀ (fun t=>(Q t).ne')
  have V:Continuous (fun t=>Real.sqrt (q d t)):=Real.continuous_sqrt.comp (q_cont_t d)
  have W:(∫t in (0:ℝ)..π/2,eJet d t)=(K d-E d)/(2*(1-d)):=by
    simp_rw [H,intervalIntegral.integral_div]
    have I:IntervalIntegrable (fun t=>(Real.sqrt (q d t))⁻¹) volume 0 (π/2):=U.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub I (V.intervalIntegrable _ _)]
    rfl
  have J:=E_deriv_measure D D1
  rwa [W] at J

lemma E_zero:E 0=1:=by
  unfold E
  have H:∀t∈uIcc (0:ℝ) (π/2),Real.sqrt (q 0 t)=Real.sin t:=by
    rw [uIcc_of_le (by positivity : (0:ℝ)≤π/2)]
    intro t T
    have S:0≤Real.sin t:=Real.sin_nonneg_of_mem_Icc ⟨T.1,T.2.trans (by linarith [Real.pi_pos])⟩
    simp [q,Real.sqrt_sq S]
  rw [intervalIntegral.integral_congr H]
  simp [integral_sin]

lemma E_limit:Tendsto E posZero (𝓝 1):=by
  rw [←E_zero]
  unfold E
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤π/2)]
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _:ℝ=>1)
  · exact Eventually.of_forall (fun d=>(Real.continuous_sqrt.comp (q_cont_t d)).measurable.aestronglyMeasurable)
  · filter_upwards [pos_small] with d D
    exact Eventually.of_forall (fun t=>by
      have H:q d t≤1:=by
        unfold q
        nlinarith [Real.sin_sq_add_cos_sq t,mul_nonneg (sub_nonneg.mpr D.2) (sq_nonneg (Real.cos t))]
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa using Real.sqrt_le_sqrt H)
  · exact integrableOn_const (by simp [Real.volume_Ioc])
  · exact Eventually.of_forall (fun t=>((Real.continuous_sqrt.comp (q_cont_d t)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)

#print axioms E_deriv
#print axioms E_limit
end AdS5CFT4.Localization.WilsonFiniteLength
