import AdS5CFT4.Gauge.ThermalDilatinoMode
import AdS5CFT4.Moduli.D3BlackThermal
/-! Dimensionful UV source/response ratio of the genuine static
regular branch for the lowest positive IIB dilatino mass mL=3/2.
The ratio is an actual radial coefficient, not an independently
assumed retarded Green normalization. Infalling analytic continuation
from ω≠0, boundary spinor source pairing and counterterms are separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Real Filter Set
open AdS5CFT4.Moduli.Black (hawkingT)
open scoped Topology

theorem exact_source_coeff {L H:ℝ}(hl:0<L)(hh:0<H):
    sourceCoefficient L H^2=(Real.sqrt 2*L^2/H)^3:=by
  have A:0<2*L^4/H^2:=by positivity
  have B: (fourth (2*L^4/H^2))^2=Real.sqrt (2*L^4/H^2):=Real.sq_sqrt (Real.sqrt_nonneg _)
  have C:Real.sqrt (2*L^4/H^2)=Real.sqrt 2*L^2/H:=by
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
      show L^4=(L^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hh.le]
  unfold sourceCoefficient basePow
  rw [show (fourth (2*L^4/H^2)^3)^2=((fourth (2*L^4/H^2))^2)^3 by ring,B,C]

theorem exact_UV_ratio {L H:ℝ}(hl:0<L)(hh:0<H):
    (sourceCoefficient L H)⁻¹/(sourceCoefficient L H)=(hawkingT L H*Real.pi/Real.sqrt 2)^3:=by
  have E:=exact_source_coeff hl hh
  have A: (sourceCoefficient L H)⁻¹/(sourceCoefficient L H)=(sourceCoefficient L H^2)⁻¹:=by
    rw [div_eq_mul_inv,←mul_inv,←pow_two]
  rw [A,E]
  unfold hawkingT
  have S:Real.sqrt (2:ℝ)≠0:=(Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hl.ne',hh.ne',S,Real.pi_ne_zero] <;>ring

theorem UV_ratio_limit {L H:ℝ}(hl:0<L)(hh:0<H):
    Tendsto (fun r=>(minus H r/uvWeight L r)/(uvWeight L r*plus H r)) atTop
      (𝓝 ((Real.pi*hawkingT L H/Real.sqrt 2)^3)):=by
  have T:=(true_UV_response hl hh).div (true_UV_source hl hh) (source_pos hl hh).ne'
  rw [exact_UV_ratio hl hh] at T
  change Tendsto (fun r=>(minus H r/uvWeight L r)/(uvWeight L r*plus H r)) atTop
    (𝓝 ((hawkingT L H*Real.pi/Real.sqrt 2)^3)) at T
  rw [mul_comm (hawkingT L H) Real.pi] at T
  exact T
#print axioms UV_ratio_limit
end AdS5CFT4.Gauge.ThermalDilatino
