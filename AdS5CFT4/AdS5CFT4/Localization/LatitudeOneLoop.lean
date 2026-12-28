import AdS5CFT4.Localization.LatitudePhaseBound
import AdS5CFT4.Localization.LatitudeCutoff
import AdS5CFT4.Localization.LatitudeGauge
/-! # Strong-coupling latitude: one-loop GS vs planar localization
The independent quadratic input is the bosonic/mixed and fermionic Jost
data of 1712.07730 §4 with its stated spin structures; the gauge input is
latitude localization. No claimed derivation of the full GS path integral.
All momentum integrals, relative regulator and coefficient are proved. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeOneLoop
open LatitudePhase LatitudeResolvent LatitudePhaseBound LatitudeCylinder LatitudeCutoff

def flat (r : ℝ) := ∫p in Ioi (0:ℝ),phase 1 p-phase r p
private theorem bi {r : ℝ} (hr : 0<r) :
    Integrable (Function.uncurry J) ((volume.restrict (Ioc r 1)).prod (volume.restrict (Ioi 0))) := by
  let μ:=volume.restrict (Ioc r 1);let ν:=volume.restrict (Ioi (0:ℝ))
  have H:=(integrable_const (1:ℝ) (μ:=μ)).mul_prod (major_int hr)
  apply H.mono' (by apply Measurable.aestronglyMeasurable;unfold Function.uncurry J den;simp only [Real.coth_eq,Real.tanh_eq];fun_prop)
  have h1 : ∀ᵐ u ∂μ.prod ν,u.1∈Ioc r 1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have h2 : ∀ᵐ u ∂μ.prod ν,u.2∈Ioi (0:ℝ) := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h1,h2] with u hs hp
  simpa [Function.uncurry] using norm_le hr hs.1.le hs.2 hp
private def L (s : ℝ) := log (1+s)/2-3*log s/2
private theorem der {s : ℝ} (h : 0<s) : HasDerivAt L (1/(2*(1+s))-3/(2*s)) s := by
  have A:=(((hasDerivAt_id' s).const_add 1).log (by positivity)).div_const 2
  have B:=((Real.hasDerivAt_log h.ne').const_mul 3).div_const 2
  apply (A.sub B).congr_deriv;field_simp [h.ne',show 1+s≠0 by positivity] <;> ring

theorem flat_value {r : ℝ} (R : r∈Ioc (0:ℝ) 1) :
    flat r=(3/2)*log r-log ((1+r)/2)/2 := by
  have h:=R.1;have h1:=R.2
  have E (p : ℝ) : phase 1 p-phase r p=∫s in Ioc r 1,J s p := by
    rw [←intervalIntegral.integral_of_le h1]
    apply Eq.symm;apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s ↦phase s p)
    · intro s hs;rw [uIcc_of_le h1] at hs;exact slope (h.trans_le hs.1) p
    · apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le h1]
      apply continuousOn_of_forall_continuousAt;intro s hs
      have h0:=h.trans_le hs.1
      unfold J den;fun_prop (disch:=positivity)
  unfold flat
  simp_rw [E]
  rw [←integral_integral_swap (bi h)]
  rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦integral_slope (h.trans hs.1)),←intervalIntegral.integral_of_le h1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=L)]
  · unfold L;rw [Real.log_one,Real.log_div (show 1+r≠0 by positivity) (by norm_num),one_add_one_eq_two];ring
  · intro s hs;rw [uIcc_of_le h1] at hs;exact der (h.trans_le hs.1)
  · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h1]
    apply continuousOn_of_forall_continuousAt; intro s hs
    have :=h.trans_le hs.1;fun_prop (disch:=positivity)

def gamma (c a : ℝ) := flat c+(radial (matchA c a)-radial a)*(∫ p in Ioi (0:ℝ),density p)
theorem covariant {c : ℝ} (C : c∈Ioc (0:ℝ) 1) :
    Tendsto (gamma c) (𝓝[>] (0:ℝ)) (𝓝 (3/2*log c)) := by
  have H:=(residual ⟨C.1.le,C.2⟩).const_add (flat c)
  rw [flat_value C,sub_add_cancel] at H
  change Tendsto (fun a ↦flat c+(radial (matchA c a)-radial a)*(∫p in Ioi (0:ℝ),density p)) _ _
  simpa only [residual_energy,mul_one,flat_value C] using H
private theorem factor {c : ℝ} (h : 0<c) : exp (-(3/2*log c))=1/(c*√c) := by
  rw [show -(3/2*log c) = -(log c + log c/2) by ring,exp_neg,exp_add,exp_log h,
    Real.sqrt_eq_rpow,Real.rpow_def_of_pos h];ring_nf
theorem matched {c : ℝ} (C : c∈Ioc (0:ℝ) 1) :
    Tendsto (fun a ↦exp (-gamma c a)) (𝓝[>] (0:ℝ)) (𝓝 (1/(c*√c))) ∧
    Tendsto (fun u : ℝ ↦exp ((1-c)*u)*LatitudeGauge.W (c*u)/LatitudeGauge.W u)
      atTop (𝓝 (1/(c*√c))) := by
  exact ⟨factor C.1 ▸ (covariant C).neg.rexp,LatitudeGauge.prefactor C.1⟩
#print axioms flat_value
#print axioms matched
end AdS5CFT4.Localization.LatitudeOneLoop

