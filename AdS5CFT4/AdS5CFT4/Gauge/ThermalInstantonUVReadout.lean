import AdS5CFT4.Gauge.ThermalInstantonLimits
import AdS5CFT4.Gauge.ThermalInstantonSource
/-! Genuine outward UV canonical momenta from the original
complex saddle's fixed-source variation. The independently
normalized D(-1) source action on the fixed background gives
the same two one-point responses. Selected homogeneous sector,
no claim of its saddle weighting in the full thermal path sum. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalInstanton
open Real Filter Set
open scoped Topology
def dilatonRead(G gs Q L H a r:ℝ):ℝ:=phiCurrent gs Q L H a r/(16*π*G)
def axionImagRead(G gs Q L H a r:ℝ):ℝ:=axionCurrent gs Q L H a r/(16*π*G)
theorem actual_canonical_read {G gs Q L H a density:ℝ}
    (hG:0<G)(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)
    (charge:Q=physicalCharge G density):
    Tendsto (dilatonRead G gs Q L H a) atTop (𝓝 (-2*π*density/gs)) ∧
    Tendsto (axionImagRead G gs Q L H a) atTop (𝓝 (-2*π*density)):=by
  have V:= (actual_shell_uv (gs:=gs) (Q:=Q) (a:=a) hL hH).1
  have A:=((tendsto_const_nhds (x:=(-Q:ℝ))).div V hg.ne').div_const (16*π*G)
  have B: -Q/gs/(16*π*G)= -2*π*density/gs:=by
    rw [charge,physicalCharge];field_simp [hg.ne',hG.ne',pi_ne_zero];ring
  rw [B] at A
  constructor
  · apply A.congr'
    filter_upwards [eventually_gt_atTop a] with r hr
    rw [dilatonRead,(outer_currents hg hQ hL hH ha hr).1]
    change -Q/field gs Q L H a r/(16*π*G) =_
    rw [outer hr.le]
    rfl
  · have N:-Q/(16*π*G)= -2*π*density:=by
      rw [charge,physicalCharge];field_simp [hG.ne',pi_ne_zero];ring
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with r hr
    rw [axionImagRead,(outer_currents hg hQ hL hH ha hr).2.1,N]
def boundaryDMinusOne(density φ χ:ℝ):ℂ:=2*π*density*((exp (-φ):ℂ)-Complex.I*χ)
theorem true_boundary_source_derivatives(density φ χ:ℝ):
    HasDerivAt (fun t:ℝ=>boundaryDMinusOne density t χ) (-2*π*density*exp (-φ):ℂ) φ ∧
    HasDerivAt (fun t:ℝ=>boundaryDMinusOne density φ t) (-2*π*density*Complex.I:ℂ) χ:=by
  constructor
  · have A:=((hasDerivAt_id' φ).neg.exp).ofReal_comp
    unfold boundaryDMinusOne
    convert (A.sub_const (Complex.I*(χ:ℂ))).const_mul ((2*π*density:ℝ):ℂ) using 1
    · funext t
      change (2*π:ℂ)*density*((exp (-t):ℂ)-Complex.I*χ)=((2*π*density:ℝ):ℂ)*((exp (-t):ℂ)-Complex.I*χ)
      push_cast
      ring
    · change -2*π*density*(exp (-φ):ℂ)=((2*π*density:ℝ):ℂ)*((exp (-φ)*(-1):ℝ):ℂ)
      push_cast
      ring
  · have A:HasDerivAt (fun t:ℝ=>Complex.I*(t:ℂ)) Complex.I χ:=by
      simpa using (((hasDerivAt_id' χ).ofReal_comp).const_mul Complex.I)
    unfold boundaryDMinusOne
    convert ((A.const_sub (exp (-φ):ℂ)).const_mul ((2*π*density:ℝ):ℂ)) using 1 <;>push_cast <;>ring
#print axioms actual_canonical_read
#print axioms true_boundary_source_derivatives
end AdS5CFT4.Gauge.ThermalInstanton
