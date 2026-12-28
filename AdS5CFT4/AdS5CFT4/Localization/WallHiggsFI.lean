import AdS5CFT4.Localization.WallHiggsOrdered
/-! Independent FI gauge-trace test: integrate the derivative
of the actual localized complex Cartan density. Its two ends
vanish exponentially, all terms are L¹, and the midpoint
Weyl-order contraction sum is measured rather than assigned. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.WallHiggs
open BoundaryMatter AdS4CFT3.Oscillatory

theorem hD(σ:ℝ):HasDerivAt h (-π*tanh (π*σ)*h σ) σ:=by
  unfold h
  have H:=((Real.hasDerivAt_cosh (π*σ)).comp σ ((hasDerivAt_id' σ).const_mul π)).const_mul 2
  convert H.inv (by positivity : 2*cosh (π*σ)≠0) using 1 <;> try rfl
  simp only [Function.comp_apply]
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos _).ne']
  <;>ring

theorem phaseD(η σ:ℝ):HasDerivAt (fun s:ℝ=>char η (2*π*s))
    (((2*π*η:ℝ):ℂ)*Complex.I*char η (2*π*σ)) σ:=by
  unfold char
  have H:=(((hasDerivAt_id' σ).const_mul (2*π*η)).ofReal_comp).mul_const Complex.I
  convert H.cexp using 1
  · funext s;congr 1;push_cast;ring
  · push_cast;ring

def gaugeTrace(σ:ℝ):ℝ:=tanh (π*σ)

theorem actualDerivative(η σ:ℝ):HasDerivAt (weight 2 η)
    (2*(π:ℂ)*((η:ℂ)*Complex.I-(gaugeTrace σ:ℂ))*weight 2 η σ) σ:=by
  have H:= ((hD σ).ofReal_comp.pow 2).mul (phaseD η σ)
  unfold gaugeTrace weight
  convert H using 1
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem trace_L1(η:ℝ):Integrable (fun σ:ℝ=>(gaugeTrace σ:ℂ)*weight 2 η σ):=by
  apply (weight_L1 (by decide:0<(2:ℕ)) η).norm.mono'
  · exact (show Continuous (fun σ:ℝ=>(gaugeTrace σ:ℂ)*weight 2 η σ) by
      unfold gaugeTrace weight h char
      simp_rw [tanh_eq_sinh_div_cosh]
      fun_prop (disch:=intro;positivity)).aestronglyMeasurable
  · filter_upwards with σ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_lt_one _).le

theorem derivative_L1(η:ℝ):Integrable (fun σ:ℝ=>2*(π:ℂ)*((η:ℂ)*Complex.I-(gaugeTrace σ:ℂ))*weight 2 η σ):=by
  have E(σ:ℝ):2*(π:ℂ)*((η:ℂ)*Complex.I-(gaugeTrace σ:ℂ))*weight 2 η σ=
    2*(π:ℂ)*((η:ℂ)*Complex.I*weight 2 η σ-(gaugeTrace σ:ℂ)*weight 2 η σ):=by ring
  simp_rw [E]
  exact (((weight_L1 (by decide:0<(2:ℕ)) η).const_mul _).sub (trace_L1 η)).const_mul _

theorem h_top_bound(σ:ℝ):h σ≤exp (-π*σ):=by
  unfold h
  rw [show -π*σ=-(π*σ) by ring,exp_neg]
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  rw [cosh_eq]
  linarith [exp_pos (-(π*σ))]
theorem h_bot_bound(σ:ℝ):h σ≤exp (π*σ):=by
  unfold h
  rw [show exp (π*σ)=(exp (-(π*σ)))⁻¹ by rw [←exp_neg,neg_neg]]
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  rw [cosh_eq]
  linarith [exp_pos (π*σ)]

theorem norm_weight(η σ:ℝ):‖weight 2 η σ‖=h σ^2:=by
  rw [weight,norm_mul,char_norm,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h_pos σ)]
theorem weight_top(η:ℝ):Tendsto (weight 2 η) atTop (𝓝 0):=by
  have E:Tendsto (fun σ:ℝ=>exp (-(π*σ))) atTop (𝓝 0):=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos pi_pos).2 tendsto_id)
  apply squeeze_zero_norm' _ (by simpa using E.pow 2)
  filter_upwards with σ
  rw [norm_weight,show -(π*σ)=-π*σ by ring]
  exact pow_le_pow_left₀ (h_pos σ).le (h_top_bound _) _
theorem weight_bot(η:ℝ):Tendsto (weight 2 η) atBot (𝓝 0):=by
  have E:Tendsto (fun σ:ℝ=>exp (π*σ)) atBot (𝓝 0):=
    tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos pi_pos).2 tendsto_id)
  apply squeeze_zero_norm' _ (by simpa using E.pow 2)
  filter_upwards with σ
  rw [norm_weight]
  exact pow_le_pow_left₀ (h_pos σ).le (h_bot_bound _) _

theorem FI_identity(η:ℝ):
    (∫σ:ℝ,(gaugeTrace σ:ℂ)*weight 2 η σ)=(η:ℂ)*Complex.I*(∫σ,weight 2 η σ):=by
  have J:=integral_of_hasDerivAt_of_tendsto (actualDerivative η)
    (derivative_L1 η) (weight_bot η) (weight_top η)
  have E(σ:ℝ):2*(π:ℂ)*((η:ℂ)*Complex.I-(gaugeTrace σ:ℂ))*weight 2 η σ=
    2*(π:ℂ)*((η:ℂ)*Complex.I*weight 2 η σ-(gaugeTrace σ:ℂ)*weight 2 η σ):=by ring
  simp_rw [E] at J
  rw [integral_const_mul,integral_sub ((weight_L1 (by decide:0<(2:ℕ)) η).const_mul _) (trace_L1 η),
    integral_const_mul,sub_self] at J
  have P:(2:ℂ)*(π:ℂ)≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp J).resolve_left P)).symm

theorem actual_Weyl_gauge_level(η:ℝ):average η gaugeTrace=(η:ℂ)*Complex.I:=by
  unfold average
  simp_rw [mul_comm (weight 2 η _)]
  rw [FI_identity,measured_partition (by decide:0<(2:ℕ))]
  have G:(gammaWeight 2 η:ℂ)≠0:=by exact_mod_cast (gammaWeight_pos (by decide:0<(2:ℕ)) η).ne'
  field_simp [G]

theorem midpoint_trace{ℓ:ℝ}(L:0<ℓ)(σ:ℝ):
    ℓ*(green ℓ σ 0+green ℓ σ 0)=gaugeTrace σ:=by
  simp [green,gaugeTrace]
  field_simp [L.ne']
  <;>ring

#print axioms actualDerivative
#print axioms FI_identity
#print axioms actual_Weyl_gauge_level
end AdS5CFT4.Localization.WallHiggs
