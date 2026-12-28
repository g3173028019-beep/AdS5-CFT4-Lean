import AdS5CFT4.Protected.TauKKGlobalModeJet
/-! True selected charged global ground contact of the nonzero
KK disk scalar. The external Lorentzian derivative and internal
gradient contributions have different coefficients; their
normalizable KG ground-mode integral is evaluated independently.
At first order H1=-L1 in free canonical velocities is the stated
physical prescription, and the charged two-particle word has
two creators/two annihilators (not the real φ⁴ multiplicity).
No full bulk mixing/anomalous dimension follows. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
open Real MeasureTheory Finset AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open AdS5CFT4.Protected.Tau.Disk
open AdS5CFT4.Protected.GlobalQuartic
open scoped Interval Classical

lemma weighted_ground_beta{Δ:ℝ}(hΔ:2≤Δ):
 (∫x in (0:ℝ)..1,x*(1-x)^(2*Δ-3)*(2*x-1))=
  (2-Δ)/Δ*(1/((2*Δ-2)*(2*Δ-1))):=by
 have I:Continuous (fun x:ℝ=>x*(1-x)^(2*Δ-3)):=
   continuous_id.mul ((Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id))
 have J:Continuous (fun x:ℝ=>x*(1-x)^(2*(Δ+1/2)-3)):=
   continuous_id.mul ((Real.continuous_rpow_const (by linarith)).comp (continuous_const.sub continuous_id))
 have E:(∫x in (0:ℝ)..1,x*(1-x)^(2*Δ-3)*(2*x-1))=
   ∫x in (0:ℝ)..1,x*(1-x)^(2*Δ-3)-2*(x*(1-x)^(2*(Δ+1/2)-3)):=by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  dsimp only
  rw [show 2*(Δ+1/2)-3=(2*Δ-3)+1 by ring,rpow_add (sub_pos.mpr hx.2),rpow_one]
  ring
 rw [E,intervalIntegral.integral_sub (I.intervalIntegrable 0 1) ((J.const_mul _).intervalIntegrable 0 1),
   intervalIntegral.integral_const_mul,ground_beta hΔ,ground_beta (show 2≤Δ+1/2 by linarith)]
 rw [show 2*(Δ+1/2)-2=2*Δ-1 by ring,show 2*(Δ+1/2)-1=2*Δ by ring]
 field_simp [show Δ≠0 by linarith,show 2*Δ-2≠0 by linarith,show 2*Δ-1≠0 by linarith]
 <;> ring_nf <;> field_simp [show -1+Δ≠0 by linarith] <;> ring

def derivativeGround(L Δ:ℝ):ℝ:=area3.real Set.univ*
 (∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L Δ x^2*
   jetPair (fun i j=>compactInverse L x i j) (modeJet L Δ x))

theorem actual_derivative_ground{L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):
 derivativeGround L Δ= Δ*(2-Δ)/L^2*quarticVolume L Δ:=by
 have E:(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L Δ x^2*
    jetPair (fun i j=>compactInverse L x i j) (modeJet L Δ x))=
  ((L^5/2)*(normFactor L Δ)^2*Δ^2/L^2)*(∫x in (0:ℝ)..1,x*(1-x)^(2*Δ-3)*(2*x-1)):=by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  dsimp only
  rw [actual_global_kinetic hL hΔ hx.2]
  have H:=true_quartic_integrand hL hΔ hx.1 hx.2
  linear_combination (Δ^2/L^2*(2*x-1))*H
 unfold derivativeGround
 rw [E,weighted_ground_beta hΔ,actual_norm_factor hL hΔ,measured_quartic hL hΔ,unit3_area]
 field_simp [hL.ne',Real.pi_ne_zero,show Δ≠0 by linarith,show 2*Δ-2≠0 by linarith,show 2*Δ-1≠0 by linarith]
 ring

def sigmaGround(L:ℝ)(k:ℕ):ℝ:=
 derivativeGround L ((k:ℝ)+4)+(k:ℝ)*(k+2)/L^2*quarticVolume L ((k:ℝ)+4)

theorem actual_sigma_ground{L:ℝ}(hL:0<L)(k:ℕ):
 sigmaGround L k= -(4*((k:ℝ)+2))/L^2*quarticVolume L ((k:ℝ)+4):=by
 unfold sigmaGround
 rw [actual_derivative_ground hL (show 2≤(k:ℝ)+4 by linarith [Nat.cast_nonneg (α:=ℝ) k])]
 ring

/-- Two same-charge ground quanta: actual normal-order word
a†²a² with a† and a defined on the true occupation coefficients. -/
theorem charged_pair_read:GlobalQuartic.read 2 (normalWord 2 (GlobalQuartic.basis 2))=2:=by
 rw [actual_read]
 have E:sqrt (2:ℝ)*sqrt 2=2:=by rw [←pow_two,sq_sqrt (by norm_num)]
 norm_num [normalWord,Function.iterate_succ_apply',GlobalQuartic.basis,GlobalQuartic.a,GlobalQuartic.ad,E]

def groundShift(L P:ℝ)(k:ℕ):ℝ:=
 coupling P k*GlobalQuartic.read 2 (normalWord 2 (GlobalQuartic.basis 2))*sigmaGround L k

theorem selected_ground_shift{L:ℝ}(hL:0<L)(P:ℝ)(k:ℕ):
 groundShift L P k= -coupling P k*((k:ℝ)+2)*((k:ℝ)+3)/(π^2*L^3*(2*k+7)):=by
 unfold groundShift
 rw [charged_pair_read,actual_sigma_ground hL,measured_quartic hL (show 2≤(k:ℝ)+4 by linarith [Nat.cast_nonneg (α:=ℝ) k])]
 rw [show 2*((k:ℝ)+4)-1=2*k+7 by ring]
 field_simp [hL.ne',Real.pi_ne_zero,show 2*(k:ℝ)+7≠0 by positivity]
 ring

#print axioms actual_derivative_ground
#print axioms charged_pair_read
#print axioms selected_ground_shift
end AdS5CFT4.Protected.KK.ThreeForm.TauQuartic
