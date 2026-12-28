import AdS5CFT4.Localization.DefectQuarticDomination
import AdS5CFT4.Localization.DefectQuarticXIntegral
import AdS5CFT4.Localization.DefectQuarticZIntegral
import AdS5CFT4.Localization.DefectQuarticNG
import AdS5CFT4.Localization.DefectTopConnected
/-! # Independent connected topological four-point at leading string order
Selected separated compactified boundary frame (-1,0,1,∞).
From the actual projected tree quartic polynomial and genuine
half-plane L¹ integral, evaluate the complete selected contact
contribution. Fubini is justified by the independently proved
absolute integrability; no formal subtraction of divergent
coincident D-functions. Restore four bulk-to-boundary factors
1/π and the physical tension T=L/(2π), L=√λ. Compare to the
independently measured finite-L sinh-insertion matrix moments.
The scalarNorm in the earlier gauge code is the UNCONTRACTED
two-point coefficient; the selected null polarization contracts
it by −1/2. The final ratio uses the contracted two-point norm.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticDictionary
open DefectQuarticDomination DefectQuarticTopRaw DefectQuarticPartial
open DefectQuarticXIntegral DefectQuarticZIntegral

def measured:ℝ:=∫p:ℝ×ℝ,original p.1 p.2 ∂μ
theorem actual_Witten_contact:measured= -3*π/8:=by
  unfold measured μ
  rw [integral_prod _ actual_L1]
  have E:(∫z in Ioi (0:ℝ),∫x:ℝ,original z x)=(∫z in Ioi (0:ℝ),π*radial z):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z Z
    exact actual_x_integral Z
  rw [E,integral_const_mul,actual_radial_integral]
  ring

def tension(L:ℝ):ℝ:=L/(2*π)
def bulk4(L:ℝ):ℝ:=tension L/π^4*measured
def twisted2(L:ℝ):ℝ:= -tension L/(2*π)
theorem bulk4_value(L:ℝ):bulk4 L= -3*L/(16*π^4):=by
  rw [bulk4,actual_Witten_contact,tension]
  field_simp [pi_ne_zero] <;>ring
theorem actual_normalized {L:ℝ}(L0:0<L):
    bulk4 L/(twisted2 L)^2= -3/L:=by
  rw [bulk4_value,twisted2,tension]
  field_simp [pi_ne_zero,L0.ne'] <;>ring

theorem independent_unnormalized:
    (∀ L:ℝ,bulk4 L= -3*L/(16*π^4)) ∧
    Tendsto (fun L:ℝ ↦DefectTopConnected.connected4 L/L) atTop (𝓝 (-3/(16*π^4))):=
  ⟨bulk4_value,DefectTopConnected.connected_limit⟩

theorem independent_normalized:
    Tendsto (fun L:ℝ ↦L*DefectTopConnected.connected4 L/(DefectTopOPE.scalarNorm L/2)^2) atTop (𝓝 (-3)):=by
  have H:=DefectTopConnected.connected_limit
  have D: Tendsto (fun L:ℝ ↦(DefectTopOPE.scalarNorm L/L/2)^2) atTop (𝓝 (1/(16*π^4))):=by
    convert (DefectTopOPE.norm_limit.div_const 2).pow 2 using 1
    field_simp [pi_ne_zero] <;>ring
  have Q:=H.div D (by positivity)
  rw [show (-3/(16*π^4))/(1/(16*π^4))= -3 by field_simp [pi_ne_zero]] at Q
  apply Q.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L L0
  simp only [Pi.div_apply]
  by_cases Z:DefectTopOPE.scalarNorm L=0
  · simp [Z]
  · field_simp [L0.ne',Z] <;>ring

#print axioms actual_Witten_contact
#print axioms independent_unnormalized
#print axioms independent_normalized
end AdS5CFT4.Localization.DefectQuarticDictionary
