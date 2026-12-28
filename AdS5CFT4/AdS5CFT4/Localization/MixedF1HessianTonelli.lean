import AdS5CFT4.Localization.MixedF1HessianParam
import AdS5CFT4.Localization.MixedF1HessianRadial
import AdS5CFT4.Localization.MixedF1HessianOuter
import AdS5CFT4.Localization.MixedF1Tonelli
/-! Actual signed tangential-Hessian contribution. Both pieces are
separately absolutely integrable; cancellation therefore takes place
at the level of the original worldsheet integration, not on a formal
integration by parts with unspecified boundary behavior. -/
noncomputable section
open Real Set Filter MeasureTheory ENNReal
namespace AdS5CFT4.Localization.MixedF1

def orig4(r a:ℝ)(p:ℝ×ℝ):ℝ:=p.2^3/((legA r p.2 p.1)^4*legB a p.2 p.1)
def joint4(r a:ℝ)(p:ℝ×ℝ)(u:ℝ):ℝ:=p.2^3*fp4 (legA r p.2 p.1) (legB a p.2 p.1) u

theorem orig4_meas(r a:ℝ):Measurable (orig4 r a):=by unfold orig4 legA legB;fun_prop
theorem joint4_meas(r a:ℝ):Measurable (Function.uncurry (joint4 r a)):=by unfold Function.uncurry joint4 fp4 den legA legB;fun_prop
theorem orig4_nonneg{r:ℝ}(R:0<r)(a:ℝ):0≤ᵐ[μp] orig4 r a:=by
  filter_upwards [p_ae] with p H
  unfold orig4 legA legB;positivity
theorem joint4_param_ae{r:ℝ}(R:0<r)(a:ℝ):
    ∀ᵐ p ∂μp,ENNReal.ofReal (orig4 r a p)=∫⁻u,ENNReal.ofReal (joint4 r a p u) ∂μu:=by
  filter_upwards [p_ae] with p H
  have A:0<legA r p.2 p.1:=by unfold legA;positivity
  have B:0<legB a p.2 p.1:=by unfold legB;positivity
  have T:Integrable (fp4 (legA r p.2 p.1) (legB a p.2 p.1)) μu:=
    ((fp4_cont A B).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have J:Integrable (joint4 r a p) μu:=T.const_mul (p.2^3)
  have L:0≤ᵐ[μu] joint4 r a p:=by
    filter_upwards [u_ae] with u U
    unfold joint4 fp4
    exact mul_nonneg (pow_nonneg H.le _) (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg U.1.le _)) (pow_nonneg (den_pos A B ⟨U.1.le,U.2.le⟩).le _))
  rw [←ofReal_integral_eq_lintegral_ofReal J L]
  congr 1
  unfold joint4 orig4
  rw [integral_const_mul,show (∫u,fp4 (legA r p.2 p.1) (legB a p.2 p.1) u ∂μu)=1/((legA r p.2 p.1)^4*legB a p.2 p.1) from fp4_actual A B]
  ring

theorem fixed_mass4_lintegral{M:ℝ}(H:0<M)(a:ℝ):
    (∫⁻p,ENNReal.ofReal (massive4 M a p.2 p.1) ∂μp)=ENNReal.ofReal (π/(64*M^2*sqrt M)):=by
  unfold μp
  rw [lintegral_prod _ (by unfold massive4;fun_prop)]
  have E(t:ℝ):(∫⁻z,ENNReal.ofReal (massive4 M a z t) ∂μz)=ENNReal.ofReal (1/(24*((t-a)^2+M)^3)):=by
    have K:Integrable (fun z↦massive4 M a z t) μz:=massive4_inner_i H a t
    have L:0≤ᵐ[μz] (fun z↦massive4 M a z t):=by filter_upwards [z_ae] with z Z;unfold massive4;positivity
    rw [←ofReal_integral_eq_lintegral_ofReal K L]
    exact congrArg ENNReal.ofReal (massive4_inner H a t)
  simp_rw [E]
  rw [←ofReal_integral_eq_lintegral_ofReal (t4_integrable H a) (Eventually.of_forall (fun t↦by positivity)),t4_integral H a]

theorem joint4_mass_ae{r:ℝ}(R:0<r)(a:ℝ):
    ∀ᵐ u ∂μu,(∫⁻p,ENNReal.ofReal (joint4 r a p u) ∂μp)=ENNReal.ofReal (π/16*outer4 r a u):=by
  filter_upwards [u_ae] with u U
  have H:=mass_pos R a U
  have P:0≤4*u^3:=mul_nonneg (by norm_num) (pow_nonneg U.1.le _)
  have E(p:ℝ×ℝ):joint4 r a p u=4*u^3*massive4 (mass r a u) ((1-u)*a) p.2 p.1:=by
    unfold joint4 fp4 massive4
    rw [square_complete]
    ring
  simp_rw [E,ENNReal.ofReal_mul P]
  rw [lintegral_const_mul _ (by unfold massive4;fun_prop),fixed_mass4_lintegral H,←ENNReal.ofReal_mul P]
  congr 1
  rw [←outer4_normal R a U]
  ring

theorem full4_lintegral{r:ℝ}(R:0<r)(a:ℝ):
    (∫⁻p,ENNReal.ofReal (orig4 r a p) ∂μp)=ENNReal.ofReal (π/(24*r^3*(r^2+a^2))):=by
  have M:AEMeasurable (Function.uncurry (fun p u↦ENNReal.ofReal (joint4 r a p u))) (μp.prod μu):=(ENNReal.measurable_ofReal.comp (joint4_meas r a)).aemeasurable
  rw [lintegral_congr_ae (joint4_param_ae R a),lintegral_lintegral_swap M,lintegral_congr_ae (joint4_mass_ae R a)]
  have J:Integrable (fun u↦π/16*outer4 r a u) μu:=(outer4_i R a).const_mul _
  have L:0≤ᵐ[μu] (fun u↦π/16*outer4 r a u):=by
    filter_upwards [u_ae] with u U
    unfold outer4;positivity
  rw [←ofReal_integral_eq_lintegral_ofReal J L,integral_const_mul]
  congr 1
  change π/16*(∫u in Ioo (0:ℝ) 1,outer4 r a u)=_
  rw [outer4_actual R a]
  field_simp [R.ne',show r^2+a^2≠0 by positivity];ring
theorem original4_integrable{r:ℝ}(R:0<r)(a:ℝ):Integrable (orig4 r a) μp:=by
  apply (lintegral_ofReal_ne_top_iff_integrable (orig4_meas r a).aestronglyMeasurable (orig4_nonneg R a)).mp
  rw [full4_lintegral R a];exact ofReal_ne_top
theorem actual4_mixed{r:ℝ}(R:0<r)(a:ℝ):
    (∫p,orig4 r a p ∂μp)=π/(24*r^3*(r^2+a^2)):=by
  rw [integral_eq_lintegral_of_nonneg_ae (orig4_nonneg R a) (orig4_meas r a).aestronglyMeasurable,full4_lintegral R a,ENNReal.toReal_ofReal (by positivity)]

def hessMix(r a:ℝ)(p:ℝ×ℝ):ℝ:=
  p.2/legB a p.2 p.1*(deriv (fun z↦sourceDz r z p.1) p.2+deriv (sourceDt r p.2) p.1)
theorem hessMix_split{r:ℝ}(R:0<r)(a:ℝ)(p:ℝ×ℝ):
    hessMix r a p=2*orig r a p-24*r^2*orig4 r a p:=by
  unfold hessMix orig orig4
  rw [flat_lap R];ring
theorem hessMix_i{r:ℝ}(R:0<r)(a:ℝ):Integrable (hessMix r a) μp:=by
  rw [show hessMix r a = (fun p↦2*orig r a p-24*r^2*orig4 r a p) from funext (hessMix_split R a)]
  exact ((original_integrable R a).const_mul _).sub ((original4_integrable R a).const_mul _)
theorem hessMix_actual{r:ℝ}(R:0<r)(a:ℝ):(∫p,hessMix r a p ∂μp)=0:=by
  simp_rw [hessMix_split R]
  rw [integral_sub ((original_integrable R a).const_mul _) ((original4_integrable R a).const_mul _),integral_const_mul,integral_const_mul,actual_mixed R,actual4_mixed R]
  field_simp [R.ne',show r^2+a^2≠0 by positivity];ring

#print axioms actual4_mixed
#print axioms hessMix_actual
end AdS5CFT4.Localization.MixedF1
