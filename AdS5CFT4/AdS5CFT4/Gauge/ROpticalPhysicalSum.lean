import AdS5CFT4.Gauge.ROpticalSumRule

/-! # Physical R-current spectral sum rule against the independent vacuum C_J
Variable Ω is physical (not ω/(2πT)). In the normalization of the boundary
Maxwell vacuum two-point function, the UV subtraction is π³ C_J Ω/12.
The integral is an absolutely convergent Lebesgue integral, not a
regularized assignment and not a sum over putative quasinormal residues. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open MeasureTheory Set Real Filter
open scoped Topology
def thermalExcess (L H g2 Ω:ℝ):=
  opticalConductivity L H g2 (Ω*L^2/(2*H)) - (π^3/12*((6/π^2)/(g2/L)))*Ω

private theorem units {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2) (Ω:ℝ):
    thermalExcess L H g2 Ω=RCurrent.sigmaDC L H g2*excess ((π*L^2/(2*H))*Ω):=by
  have e:π*(Ω*L^2/(2*H))=(π*L^2/(2*H))*Ω:=by ring
  unfold thermalExcess opticalConductivity spectralShape excess ratio
  rw [e];unfold RCurrent.sigmaDC
  have V:π^3/12*((6/π^2)/(g2/L))=H/(g2*L)*(π*L^2/(2*H)):=by
    field_simp [pi_ne_zero,hL.ne',hH.ne',hg.ne'];ring
  rw [V];ring

theorem optical_sum_rule {L H g2:ℝ} (hL:0<L) (hH:0<H) (hg:0<g2):
    IntegrableOn (thermalExcess L H g2) (Ioi 0) ∧
    (∫ Ω:ℝ in Ioi 0,thermalExcess L H g2 Ω)=0:=by
  let c:=π*L^2/(2*H)
  have hc:0<c:=by dsimp [c];positivity
  have e:thermalExcess L H g2=(fun Ω=>RCurrent.sigmaDC L H g2*excess (c*Ω)):=funext (units hL hH hg)
  rw [e]
  constructor
  · exact ((integrableOn_Ioi_comp_mul_left_iff excess 0 hc).mpr (by simpa using excess_integrable)).const_mul _
  · rw [integral_const_mul,integral_comp_mul_left_Ioi excess 0 hc,mul_zero,excess_integral,smul_zero,mul_zero]

#print axioms optical_sum_rule
end AdS5CFT4.Gauge.ROptics.Source
