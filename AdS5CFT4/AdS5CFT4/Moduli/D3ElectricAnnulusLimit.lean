import AdS5CFT4.Moduli.D3ElectricAnnulusAction
import AdS5CFT4.Moduli.StretchedString
import AdS5CFT4.Moduli.CoulombWeberQuantumRead
import AdS5CFT4.Moduli.D3ElectricArtanhJet
/-! Take the finite W-mass decoupling limit after solving the subcritical
electric boundary problem. The scalar Weber particle-number formula
uses the independently checked, selected fixed relative electric
background oscillator (with its parabolic-cylinder connection input). -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Moduli.ElectricAnnulus
def physicalRapidity(α E0 E1:ℝ):ℝ:=rapidity (stringScale α*E0) (stringScale α*E1)
theorem physical_rapidity_jet(E0 E1:ℝ):
 HasDerivAt (fun α=>physicalRapidity α E0 E1) (2*π*(E1-E0)) 0:=by
 have D(E:ℝ):HasDerivAt (fun α=>stringScale α*E) (2*π*E) 0:=by
  unfold stringScale
  convert ((hasDerivAt_id (0:ℝ)).const_mul (2*π)).mul_const E using 1 <;>simp
 have A(E:ℝ):HasDerivAt (fun α=>artanh (stringScale α*E)) (2*π*E) 0:=by
  have H:HasDerivAt artanh 1 (stringScale 0*E):=by simpa [stringScale] using artanh_zero_jet
  apply (H.comp 0 (D E)).congr_deriv
  ring
 apply ((A E1).sub (A E0)).congr_deriv
 ring
theorem physical_rapidity_limit(E0 E1:ℝ):
 Tendsto (fun α=>physicalRapidity α E0 E1/stringScale α) (𝓝[>]0) (𝓝 (E1-E0)):=by
 have D:=physical_rapidity_jet E0 E1
 rw [hasDerivAt_iff_tendsto_slope] at D
 have H:Tendsto (fun α=>physicalRapidity α E0 E1/α) (𝓝[>]0) (𝓝 (2*π*(E1-E0))):=by
  apply (D.mono_left (nhdsWithin_mono _ (by intro α hα;exact (show 0<α from hα).ne'))).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with α hp
  simp [_root_.slope,physicalRapidity,rapidity,stringScale,vsub_eq_sub]
  <;>ring
 have E:=H.div_const (2*π)
 rw [mul_div_cancel_left₀ _ (by positivity:2*π≠0)] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with α hp
 unfold stringScale
 ring
def physicalS(α M E0 E1:ℝ):ℝ:=
 let b0:=stringScale α*E0
 let b1:=stringScale α*E1
 let d:=stringScale α*M
 let T:=stringTension α
 action T d E0 E1 (radius (neck d b0 b1) (artanh b0))
  (slope (neck d b0 b1) (artanh b0))
lemma physical_subcritical(E:ℝ):
 ∀ᶠ α in 𝓝[>] (0:ℝ),stringScale α*E∈Ioo (-1) 1:=by
 have C:ContinuousAt (fun α:ℝ=>stringScale α*E) 0:=by unfold stringScale;fun_prop
 have D:Tendsto (fun α:ℝ=>stringScale α*E) (𝓝[>]0) (𝓝 0):=by
  simpa [stringScale] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 exact D (Ioo_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1))
theorem actual_physical_action{α M E0 E1:ℝ}(ha:0<α)(hM:0<M)(hE:E0<E1)
 (b0l:-1<stringScale α*E0)(b1u:stringScale α*E1<1):
 physicalS α M E0 E1=π*M^2/(physicalRapidity α E0 E1/stringScale α):=by
 let s:=stringScale α
 have hs:0<s:=stringScale_pos ha
 have h: s*E0<s*E1:=mul_lt_mul_of_pos_left hE hs
 have Q(E:ℝ):E=stringTension α*(s*E):=by
  change E=s⁻¹*(s*E)
  field_simp [hs.ne']
 have A:=true_annulus_action (T:=stringTension α) (mul_pos hs hM) b0l b1u h
 rw [←Q E0,←Q E1] at A
 unfold physicalS
 dsimp only
 rw [A]
 unfold stringTension physicalRapidity
 change π*s⁻¹*(s*M)^2/rapidity (s*E0) (s*E1)=π*M^2/(rapidity (s*E0) (s*E1)/s)
 have H:rapidity (s*E0) (s*E1)≠0:=(rapidity_pos b0l b1u h).ne'
 field_simp
 <;>ring
theorem actual_annulus_decouples{M E0 E1:ℝ}(hM:0<M)(hE:E0<E1):
 Tendsto (fun α=>physicalS α M E0 E1) (𝓝[>]0) (𝓝 (π*M^2/(E1-E0))):=by
 have D:Tendsto (fun α=>π*M^2/(physicalRapidity α E0 E1/stringScale α)) (𝓝[>]0) (𝓝 (π*M^2/(E1-E0))):=
  tendsto_const_nhds.div (physical_rapidity_limit E0 E1) (sub_ne_zero.mpr hE.ne')
 apply D.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),physical_subcritical E0,physical_subcritical E1] with α ha b0 b1
 exact (actual_physical_action (show 0<α from ha) hM hE b0.1 b1.2).symm
theorem actual_annulus_weight_matches_W{M E0 E1:ℝ}(hM:0<M)(hE:E0<E1):
 Tendsto (fun α=>exp (-physicalS α M E0 E1)) (𝓝[>]0)
  (𝓝 (CoulombWeber.vacuumNumber (CoulombWeber.alpha (E1-E0) (M^2))
                       (CoulombWeber.beta (E1-E0) (M^2)))):=by
 rw [CoulombWeber.actual_selected_mode_number (sub_pos.mpr hE)]
 have H:=(Real.continuous_exp.continuousAt (x:=-(π*M^2/(E1-E0)))).tendsto.comp (actual_annulus_decouples hM hE).neg
 simpa only [Function.comp_def,neg_div,neg_mul] using H
#print axioms artanh_zero_jet
#print axioms actual_annulus_decouples
#print axioms actual_annulus_weight_matches_W
end AdS5CFT4.Moduli.ElectricAnnulus
