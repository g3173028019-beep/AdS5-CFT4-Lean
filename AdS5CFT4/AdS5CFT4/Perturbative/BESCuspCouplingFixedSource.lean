import AdS5CFT4.Perturbative.BESCuspCouplingMoment
import Mathlib.MeasureTheory.Integral.Prod

/-! Differentiate the original finite-g kernel applied to a *fixed*
bounded physical state. The response does not assume differentiability
of the unknown moving solution. All spectral derivatives pay only the
finite linear thermal moment. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

theorem KfullJet_meas(g:ℝ):Measurable (fun p:ℝ×ℝ=>KfullJet g p.1 p.2):=by
  let F:ℝ→(ℝ×ℝ→ℝ):=fun h p=>h⁻¹*(Kfull (g+h) p.1 p.2-Kfull g p.1 p.2)
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) (f:=F)
  · intro h
    exact measurable_const.mul ((continuous_Kfull (g+h)).measurable.sub (continuous_Kfull g).measurable)
  · rw [tendsto_pi_nhds]
    intro p
    exact (actual_Kfull_g_jet g p.1 p.2).tendsto_slope_zero

def fixedApply(a:ℝ)(b:B)(t:ℝ):ℝ:=Happly (fullKernel a) (BtoH b) t
def fixedApplyJet(a:ℝ)(b:B)(t:ℝ):ℝ:=∫s,KfullJet a t s*b s ∂thermalMeasure

theorem fixedApply_integral(a:ℝ)(b:B)(t:ℝ):
    fixedApply a b t=∫s,Kfull a t s*b s ∂thermalMeasure:=by
  unfold fixedApply Happly
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 thermalMeasure ℝ b] with s H
  change (BtoH b) s=b s at H
  rw [H]
  rfl

theorem fixedApplyJet_meas(a:ℝ)(b:B):Measurable (fixedApplyJet a b):=by
  unfold fixedApplyJet
  exact ((KfullJet_meas a).mul (b.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem actual_fixedApply_g_jet(a:ℝ)(b:B)(t:ℝ):
    HasDerivAt (fun g=>fixedApply g b t) (fixedApplyJet a b t) a:=by
  let G:=|a|+1
  let C:=couplingJetCap G*‖b‖*(1+|t|)
  have G0:0≤G:=by positivity
  have HC:0≤couplingJetCap G:=couplingJetCap_nonneg G0
  have M:∀g:ℝ,g∈Metric.ball a 1→∀s:ℝ,‖KfullJet g t s*b s‖≤C*(1+|s|):=by
    intro g R s
    have R1:|g-a|<1:=by simpa only [Metric.mem_ball,Real.dist_eq] using R
    have Q:|g|≤G:=by
      have U:=abs_add_le (g-a) a
      rw [sub_add_cancel] at U
      unfold G;linarith
    have A:|b s|≤‖b‖:=by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm s
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _≤(couplingJetCap G*(1+|t|+|s|))*‖b‖:=
        mul_le_mul (KfullJet_bound Q _ _) A (abs_nonneg _) (by positivity)
      _≤_:=by
        have T:0≤|t| *|s|:=by positivity
        have U:=mul_le_mul_of_nonneg_left (show 1+|t|+|s|≤(1+|t|)*(1+|s|) by linarith [T])
          (mul_nonneg HC (norm_nonneg b))
        unfold C
        linarith only [U]
  have L(g:ℝ):Integrable (fun s=>Kfull g t s*b s) thermalMeasure:=by
    apply (integrable_const (major g*‖b‖)).mono'
    · exact ((kernelRow_cont (fullKernel g) t).mul b.continuous).aestronglyMeasurable
    · apply ae_of_all
      intro s
      rw [Real.norm_eq_abs,abs_mul]
      have A:|b s|≤‖b‖:=by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm s
      exact mul_le_mul (Kfull_bound _ _ _) A (abs_nonneg _) ((abs_nonneg _).trans (Kfull_bound g t s))
  simp_rw [fixedApply_integral]
  unfold fixedApplyJet
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=thermalMeasure)
    (F:=fun g s=>Kfull g t s*b s) (F':=fun g s=>KfullJet g t s*b s)
    (bound:=fun s=>C*(1+|s|)) (Metric.ball_mem_nhds a (by norm_num))
    (Eventually.of_forall (fun g=>(L g).aestronglyMeasurable)) (L a)
    (((KfullJet_meas a).comp (measurable_const.prodMk measurable_id)).mul b.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ (fun s g R=>M g R s)) (thermal_abs_linear_L1.const_mul C)
    (ae_of_all _ (fun s g _=>(actual_Kfull_g_jet g t s).mul_const (b s)))).2

def linearThermalMoment:ℝ:=∫s,1+|s| ∂thermalMeasure

theorem linearThermalMoment_nonneg:0≤linearThermalMoment:=integral_nonneg (fun _=>by positivity)

theorem fixedApplyJet_bound{a G:ℝ}(AG:|a|≤G)(b:B)(t:ℝ):
    |fixedApplyJet a b t|≤couplingJetCap G*‖b‖*linearThermalMoment*(1+|t|):=by
  have HC:0≤couplingJetCap G:=couplingJetCap_nonneg ((abs_nonneg _).trans AG)
  let C:=couplingJetCap G*‖b‖*(1+|t|)
  have H:∀ᵐ s ∂thermalMeasure,‖KfullJet a t s*b s‖≤C*(1+|s|):=by
    apply ae_of_all
    intro s
    have A:|b s|≤‖b‖:=by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm s
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _≤couplingJetCap G*(1+|t|+|s|)*‖b‖:=
        mul_le_mul (KfullJet_bound AG t s) A (abs_nonneg _) (by positivity)
      _≤_:=by
        have T:=mul_le_mul_of_nonneg_left (show 1+|t|+|s|≤(1+|t|)*(1+|s|) by nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg s)])
          (mul_nonneg HC (norm_nonneg b))
        unfold C
        linarith only [T]
  unfold fixedApplyJet
  have T:=norm_integral_le_of_norm_le (thermal_abs_linear_L1.const_mul C) H
  rw [Real.norm_eq_abs,integral_const_mul] at T
  convert T using 1
  unfold C linearThermalMoment
  ring

#print axioms actual_fixedApply_g_jet
#print axioms fixedApplyJet_bound
end AdS5CFT4.Perturbative.BES.Cusp
