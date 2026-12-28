import AdS5CFT4.Moduli.RGStripCNEC
import AdS5CFT4.Moduli.RGDiskStripIntegral
/-! The actual selected connected-strip width and conjugate-momentum
readout, integrated in the regular warp coordinate. The universal
kernel is integrable even at the turning point. Its normalized
positive integral transfers NEC monotonicity from P to the
dimensionless quantity ℓ³e^(3A*). Direction in ℓ additionally
requires a monotone physical branch; no global HRT minimum stated. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.StripC
open Real Filter Set MeasureTheory
open scoped Topology
def K(t:ℝ):ℝ:=exp (-t)/sqrt (exp (6*t)-1)
def scaledHalf(P:ℝ→ℝ)(s:ℝ):ℝ:=∫t in Ioi (0:ℝ),K t*P (s+t)
def fullWidth(P:ℝ→ℝ)(s:ℝ):ℝ:=2*(∫t in Ioi (0:ℝ),slope (s+t) s (P (s+t)))
def stripMeasure(P:ℝ→ℝ)(s:ℝ):ℝ:=(2*scaledHalf P s)^3

theorem K_nonneg(t:ℝ):0≤K t:=by unfold K;positivity
theorem K_eval_pos {t:ℝ}(tp:0<t):0<K t:=by
  unfold K
  exact div_pos (exp_pos _) (sqrt_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (by linarith))))
theorem K_meas:Measurable K:=by unfold K;fun_prop
theorem K_integrable:IntegrableOn K (Ioi 0):=by
  let B:=Disk.CB.Strip.capKernel 1 (3/2)
  have J:IntegrableOn B (Ioi 0):=Disk.CB.Strip.cap_integrable (by norm_num) (by norm_num)
  apply J.mono' K_meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t tp
  have E:B t=1/sqrt (exp (6*t)-1):=by
    unfold B Disk.CB.Strip.capKernel Disk.CB.k
    norm_num
  rw [E,Real.norm_eq_abs,abs_of_nonneg (K_nonneg t)]
  unfold K
  have D:0<sqrt (exp (6*t)-1):=sqrt_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (by linarith [show 0<t from tp])))
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith [show 0<t from tp])) D.le

theorem K_mass_pos:0<(∫t in Ioi (0:ℝ),K t):=by
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ K_nonneg) K_integrable).mpr
  have h:Ioo (0:ℝ) 1⊆Function.support K:=fun t ht=>(K_eval_pos ht.1).ne'
  have E:(volume.restrict (Ioi (0:ℝ))) (Ioo 0 1)=ENNReal.ofReal 1:=by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (show Ioo (0:ℝ) 1⊆Ioi 0 from fun t ht=>ht.1),Real.volume_Ioo,sub_zero]
  exact lt_of_lt_of_le (by rw [E];norm_num) (measure_mono h)

theorem weighted_int {P:ℝ→ℝ}{L:ℝ}(pm:Measurable P)(pn:∀a,0≤P a)(pb:∀a,P a≤L)(s:ℝ):
    IntegrableOn (fun t=>K t*P (s+t)) (Ioi 0):=by
  apply (K_integrable.const_mul L).mono'
  · exact (K_meas.mul (pm.comp (continuous_const.add continuous_id).measurable)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (K_nonneg t) (pn _))]
    exact (mul_le_mul_of_nonneg_left (pb _) (K_nonneg t)).trans_eq (mul_comm _ _)

theorem width_actual(P:ℝ→ℝ)(s:ℝ):exp s*fullWidth P s=2*scaledHalf P s:=by
  unfold fullWidth scaledHalf
  have E(t:ℝ):slope (s+t) s (P (s+t))=exp (-s)*(K t*P (s+t)):=by
    unfold slope K
    rw [show s+t-s=t by ring,show -(s+t)= -s+ -t by ring,exp_add]
    ring
  simp_rw [E,integral_const_mul]
  have M:exp s*exp (-s)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  rw [show exp s*(2*(exp (-s)*(∫t in Ioi (0:ℝ),K t*P (s+t))))=
      2*(exp s*exp (-s))*(∫t in Ioi (0:ℝ),K t*P (s+t)) by ring]
  rw [M,mul_one]

theorem actual_dimensionless(P:ℝ→ℝ)(s:ℝ):
    fullWidth P s^3*exp (3*s)=stripMeasure P s:=by
  unfold stripMeasure
  rw [←width_actual P s,mul_pow,←exp_nat_mul]
  norm_num
  ring

theorem strip_monotone {P:ℝ→ℝ}{L:ℝ}(pm:Measurable P)(pn:∀a,0≤P a)
    (pb:∀a,P a≤L)(mono:Monotone P):Monotone (stripMeasure P):=by
  intro a b ab
  have H:scaledHalf P a≤scaledHalf P b:=integral_mono_ae
    (weighted_int pm pn pb a) (weighted_int pm pn pb b)
    (ae_of_all _ fun t=>mul_le_mul_of_nonneg_left (mono (show a+t≤b+t by linarith)) (K_nonneg t))
  have N:0≤scaledHalf P a:=integral_nonneg fun t=>mul_nonneg (K_nonneg t) (pn _)
  unfold stripMeasure
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem UV_bound {P:ℝ→ℝ}{L:ℝ}(pm:Measurable P)(pn:∀a,0≤P a)(pb:∀a,P a≤L)(s:ℝ):
    stripMeasure P s≤(2*L*(∫t in Ioi (0:ℝ),K t))^3:=by
  have H:scaledHalf P s≤L*(∫t in Ioi (0:ℝ),K t):=by
    rw [←integral_const_mul]
    exact integral_mono_ae (weighted_int pm pn pb s) (K_integrable.const_mul L)
      (ae_of_all _ fun t=>(mul_le_mul_of_nonneg_left (pb _) (K_nonneg t)).trans_eq (mul_comm _ _))
  have N:0≤scaledHalf P s:=integral_nonneg fun t=>mul_nonneg (K_nonneg t) (pn _)
  unfold stripMeasure
  apply pow_le_pow_left₀ (by positivity)
  linarith

#print axioms K_integrable
#print axioms actual_dimensionless
#print axioms strip_monotone
#print axioms UV_bound
end AdS5CFT4.Moduli.RGWall.StripC
