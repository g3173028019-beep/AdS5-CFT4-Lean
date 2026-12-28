import AdS5CFT4.Localization.MixedF1Radial
import AdS5CFT4.Localization.MixedF1Outer
/-! Actual positive-measure Feynman/Tonelli exchange for the physical
mixed Witten diagram, including all z>0 and τ∈ℝ, no contour or radial
cutoff. Only after proving the finite lintegral do we read a Bochner
integral. -/
noncomputable section
open Real Set Filter MeasureTheory ENNReal
namespace AdS5CFT4.Localization.MixedF1

abbrev μz:Measure ℝ:=volume.restrict (Ioi 0)
abbrev μu:Measure ℝ:=volume.restrict (Ioo 0 1)
abbrev μp:Measure (ℝ×ℝ):=(volume:Measure ℝ).prod μz
def orig(r a:ℝ)(p:ℝ×ℝ):ℝ:=p.2/((legA r p.2 p.1)^2*legB a p.2 p.1)
def joint(r a:ℝ)(p:ℝ×ℝ)(u:ℝ):ℝ:=p.2*fp (legA r p.2 p.1) (legB a p.2 p.1) u

theorem z_ae:∀ᵐ z ∂μz,0<z:=ae_restrict_mem measurableSet_Ioi
theorem u_ae:∀ᵐ u ∂μu,u∈Ioo (0:ℝ) 1:=ae_restrict_mem measurableSet_Ioo
theorem p_ae:∀ᵐ p ∂μp,0<p.2:=by
  unfold μp;apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
  exact Eventually.of_forall (fun _↦z_ae)
theorem orig_meas(r a:ℝ):Measurable (orig r a):=by unfold orig legA legB;fun_prop
theorem joint_meas(r a:ℝ):Measurable (Function.uncurry (joint r a)):=by unfold Function.uncurry joint fp den legA legB;fun_prop

theorem orig_nonneg{r:ℝ}(R:0<r)(a:ℝ):0≤ᵐ[μp] orig r a:=by
  filter_upwards [p_ae] with p H
  unfold orig legA legB;positivity
theorem joint_param_ae{r:ℝ}(R:0<r)(a:ℝ):
    ∀ᵐ p ∂μp,ENNReal.ofReal (orig r a p)=∫⁻u,ENNReal.ofReal (joint r a p u) ∂μu:=by
  filter_upwards [p_ae] with p H
  have A:0<legA r p.2 p.1:=by unfold legA;positivity
  have B:0<legB a p.2 p.1:=by unfold legB;positivity
  have T:Integrable (fp (legA r p.2 p.1) (legB a p.2 p.1)) μu:=
    ((fp_cont A B).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have J:Integrable (joint r a p) μu:=T.const_mul p.2
  have L:0≤ᵐ[μu] joint r a p:=by
    filter_upwards [u_ae] with u U
    unfold joint fp
    exact mul_nonneg H.le (div_nonneg (mul_nonneg (by norm_num) U.1.le) (pow_nonneg (den_pos A B ⟨U.1.le,U.2.le⟩).le _))
  rw [←ofReal_integral_eq_lintegral_ofReal J L]
  congr 1
  unfold joint orig
  rw [integral_const_mul,show (∫u,fp (legA r p.2 p.1) (legB a p.2 p.1) u ∂μu)=1/((legA r p.2 p.1)^2*legB a p.2 p.1) from actual_param A B]
  ring

theorem fixed_mass_lintegral{M:ℝ}(H:0<M)(a:ℝ):
    (∫⁻p,ENNReal.ofReal (massive M a p.2 p.1) ∂μp)=ENNReal.ofReal (π/(8*M*sqrt M)):=by
  unfold μp
  rw [lintegral_prod _ (by unfold massive;fun_prop)]
  have E(t:ℝ):(∫⁻z,ENNReal.ofReal (massive M a z t) ∂μz)=ENNReal.ofReal (1/(4*((t-a)^2+M)^2)):=by
    have K:Integrable (fun z↦massive M a z t) μz:=massive_inner_i H a t
    have L:0≤ᵐ[μz] (fun z↦massive M a z t):=by filter_upwards [z_ae] with z Z;unfold massive;positivity
    rw [←ofReal_integral_eq_lintegral_ofReal K L]
    exact congrArg ENNReal.ofReal (massive_inner H a t)
  simp_rw [E]
  rw [←ofReal_integral_eq_lintegral_ofReal (t_integrable H a) (Eventually.of_forall (fun t↦by positivity)),t_integral H a]

theorem joint_mass_ae{r:ℝ}(R:0<r)(a:ℝ):
    ∀ᵐ u ∂μu,(∫⁻p,ENNReal.ofReal (joint r a p u) ∂μp)=ENNReal.ofReal (π/4*outer r a u):=by
  filter_upwards [u_ae] with u U
  have H:=mass_pos R a U
  have E(p:ℝ×ℝ):joint r a p u=2*u*massive (mass r a u) ((1-u)*a) p.2 p.1:=by
    unfold joint fp massive
    rw [square_complete]
    ring
  simp_rw [E,ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ)≤2) U.1.le)]
  rw [lintegral_const_mul _ (by unfold massive;fun_prop),fixed_mass_lintegral H,←ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ)≤2) U.1.le)]
  congr 1
  unfold outer
  ring

theorem full_lintegral{r:ℝ}(R:0<r)(a:ℝ):
    (∫⁻p,ENNReal.ofReal (orig r a p) ∂μp)=ENNReal.ofReal (π/(2*r*(r^2+a^2))):=by
  have M:AEMeasurable (Function.uncurry (fun p u↦ENNReal.ofReal (joint r a p u))) (μp.prod μu):=(ENNReal.measurable_ofReal.comp (joint_meas r a)).aemeasurable
  rw [lintegral_congr_ae (joint_param_ae R a),lintegral_lintegral_swap M,
    lintegral_congr_ae (joint_mass_ae R a)]
  have J:Integrable (fun u↦π/4*outer r a u) μu:=(outer_i R a).const_mul _
  have L:0≤ᵐ[μu] (fun u↦π/4*outer r a u):=by 
    filter_upwards [u_ae] with u U
    exact mul_nonneg (by positivity) (div_nonneg U.1.le (mul_nonneg (mass_pos R a U).le (sqrt_nonneg _)))
  rw [←ofReal_integral_eq_lintegral_ofReal J L,integral_const_mul]
  congr 1
  change π/4*(∫u in Ioo (0:ℝ) 1,outer r a u)=_
  rw [outer_actual R a]
  field_simp [R.ne',show r^2+a^2≠0 by positivity];ring
theorem original_integrable{r:ℝ}(R:0<r)(a:ℝ):Integrable (orig r a) μp:=by
  apply (lintegral_ofReal_ne_top_iff_integrable (orig_meas r a).aestronglyMeasurable (orig_nonneg R a)).mp
  rw [full_lintegral R a];exact ofReal_ne_top
theorem actual_mixed{r:ℝ}(R:0<r)(a:ℝ):
    (∫p,orig r a p ∂μp)=π/(2*r*(r^2+a^2)):=by
  rw [integral_eq_lintegral_of_nonneg_ae (orig_nonneg R a) (orig_meas r a).aestronglyMeasurable,full_lintegral R a,ENNReal.toReal_ofReal (by positivity)]
#print axioms full_lintegral
#print axioms actual_mixed
end AdS5CFT4.Localization.MixedF1
