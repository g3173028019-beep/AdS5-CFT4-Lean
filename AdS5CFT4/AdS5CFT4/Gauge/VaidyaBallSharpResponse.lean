import AdS5CFT4.Gauge.VaidyaBallLinearResponse
/-! Actual sharp ingoing shell response of the vacuum ball. For t_b≥0
only t<t_b/R contributes. Integration of the true response kernel
gives the full selected leading-mass thermalization curve: rise
quadratically, saturate at t_b=R, and remain ≤the final modular
energy. No finite-amplitude HRT time or global nonlinear quench
minimum is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Ball
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Gauge.ThermalBall
def sharp (v:ℝ):ℝ:=if 0<v then 1 else 0
theorem sharp_measurable:Measurable sharp:=by
  unfold sharp
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
theorem sharp_bounds (v:ℝ):0≤sharp v ∧ sharp v≤1:=by unfold sharp;split_ifs <;>norm_num
def front (tb R:ℝ):ℝ:=min (tb/R) 1
theorem front_range {tb R:ℝ} (rp:0<R) (tp:0≤tb):0≤front tb R ∧ front tb R≤1:=by
  unfold front
  exact ⟨le_min (div_nonneg tp rp.le) zero_le_one,min_le_right _ _⟩
theorem kernel_on_front {tb R t:ℝ} (rp:0<R) (tp:0≤tb) (ht:t∈Ioo (0:ℝ) 1):
    ThermalBall.firstDensity t*sharp (vCoord tb R t)=(Ioo (0:ℝ) (front tb R)).indicator (fun t=>moment 0 t/2) t:=by
  have H:0<vCoord tb R t ↔ t<front tb R:=by
    unfold vCoord front
    rw [lt_min_iff,lt_div_iff₀ rp]
    constructor
    · intro E;exact ⟨by linarith,ht.2⟩
    · intro E;linarith [E.1]
  by_cases h:t<front tb R
  · rw [sharp,if_pos (H.mpr h),mul_one,Set.indicator_of_mem (show t∈Ioo (0:ℝ) (front tb R) from ⟨ht.1,h⟩)]
    exact firstDensity_poly ht
  · rw [sharp,if_neg (fun E=>h (H.mp E)),mul_zero,Set.indicator_of_notMem (show t∉Ioo (0:ℝ) (front tb R) from fun E=>h E.2)]
theorem front_integral {s:ℝ} (s0:0≤s) (s1:s≤1):
    (∫t:ℝ in Ioo 0 s,moment 0 t/2)=(1-(ang s)^5)/10:=by
  have C:Continuous primitive0:=by unfold primitive0;exact (angle_cont.pow 5).neg.div_const 5
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s0 C.continuousOn
    (fun t ht=>primitive0_jet ⟨ht.1,ht.2.trans_le s1⟩) ((moment_cont 0).intervalIntegrable 0 s)
  rw [intervalIntegral.integral_of_le s0,integral_Ioc_eq_integral_Ioo] at H
  rw [integral_div,H]
  norm_num [primitive0,ang] <;> ring
theorem actual_sharp_coefficient {tb R:ℝ} (rp:0<R) (tp:0≤tb):
    shapeResponse tb R sharp=(1-(ang (front tb R))^5)/10:=by
  have ⟨s0,s1⟩:=front_range rp tp
  unfold shapeResponse
  rw [setIntegral_congr_fun measurableSet_Ioo (fun t ht=>kernel_on_front rp tp ht),
    integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have H:Ioo (0:ℝ) (front tb R) ∩ Ioo (0:ℝ) 1=Ioo 0 (front tb R):=by
    exact inter_eq_left.mpr (Ioo_subset_Ioo_right s1)
  rw [H,front_integral s0 s1]
theorem quench_area_slope {tb R:ℝ} (rp:0<R) (tp:0≤tb):
    Tendsto (fun m:ℝ=>areaExcess tb R m sharp/m) (𝓝[>] (0:ℝ)) (𝓝 ((1-(ang (front tb R))^5)/10)):=by
  rw [←actual_sharp_coefficient rp tp]
  exact actual_linear_response tb R sharp_measurable sharp_bounds
theorem before_shell {tb R:ℝ} (rp:0<R) (tp:tb≤0):shapeResponse tb R sharp=0:=by
  unfold shapeResponse
  have E:∀t∈Ioo (0:ℝ) 1,ThermalBall.firstDensity t*sharp (vCoord tb R t)=0:=by
    intro t ht
    have V:¬0<vCoord tb R t:=by unfold vCoord;linarith [mul_pos rp ht.1]
    simp [sharp,V]
  rw [setIntegral_congr_fun measurableSet_Ioo E]
  simp
theorem after_saturation {tb R:ℝ} (rp:0<R) (h:R≤tb):shapeResponse tb R sharp=1/10:=by
  rw [actual_sharp_coefficient rp (rp.le.trans h)]
  have E:1≤tb/R:=(le_div_iff₀ rp).mpr (by simpa using h)
  rw [front,min_eq_right E]
  norm_num [ang]
theorem unsaturated {tb R:ℝ} (rp:0<R) (tp:0≤tb) (h:tb<R):shapeResponse tb R sharp<1/10:=by
  rw [actual_sharp_coefficient rp tp]
  have h1:tb/R<1:=(div_lt_iff₀ rp).mpr (by simpa using h)
  have h0:0≤tb/R:=div_nonneg tp rp.le
  rw [front,min_eq_left h1.le]
  have A:0<ang (tb/R):=sqrt_pos.mpr (sub_pos.mpr (by simpa using (sq_lt_sq₀ h0 zero_le_one).mpr h1))
  nlinarith [pow_pos A 5]
theorem sharp_monotone {R:ℝ} (rp:0<R) {t₁ t₂:ℝ} (h0:0≤t₁) (h:t₁≤t₂):
    shapeResponse t₁ R sharp≤shapeResponse t₂ R sharp:=by
  rw [actual_sharp_coefficient rp h0,actual_sharp_coefficient rp (h0.trans h)]
  have H:front t₁ R≤front t₂ R:=min_le_min_right _ (div_le_div_of_nonneg_right h rp.le)
  have A:ang (front t₂ R)≤ang (front t₁ R):=by
    unfold ang
    exact sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (front_range rp h0).1 H 2) _)
  linarith [pow_le_pow_left₀ (show 0≤ang (front t₂ R) from sqrt_nonneg _) A 5]
theorem early_growth:
    Tendsto (fun t:ℝ=>shapeResponse t 1 sharp/t^2) (𝓝[>] (0:ℝ)) (𝓝 (1/4)):=by
  have J:HasDerivAt (fun s:ℝ=>1-(sqrt (1-s))^5) (5/2) 0:=by
    apply (((((hasDerivAt_id' (0:ℝ)).const_sub 1).sqrt (by norm_num:1-(0:ℝ)≠0)).pow 5).const_sub 1).congr_deriv
    norm_num
  have F:Tendsto (fun s:ℝ=>(1-(sqrt (1-s))^5)/s) (𝓝[>] (0:ℝ)) (𝓝 (5/2)):=by
    simpa only [zero_add,sub_zero,sqrt_one,one_pow,sub_self,smul_eq_mul,div_eq_mul_inv,mul_comm] using J.tendsto_slope_zero_right
  have near:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  have C:Tendsto (fun t:ℝ=>t^2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by
      have H:ContinuousAt (fun t:ℝ=>t^2) 0:=by fun_prop
      simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),
      near.mono (fun t ht=>show t^2∈Ioi (0:ℝ) from pow_pos ht 2)⟩
  have H:=(F.comp C).div_const 10
  have E:(5/2:ℝ)/10=1/4:=by norm_num
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht h1
  have ht0:0<t:=ht
  rw [actual_sharp_coefficient zero_lt_one ht0.le,front,div_one,min_eq_left h1.le]
  unfold Function.comp ang
  ring
#print axioms actual_sharp_coefficient
#print axioms quench_area_slope
#print axioms sharp_monotone
#print axioms early_growth
end AdS5CFT4.Gauge.Vaidya.Ball

