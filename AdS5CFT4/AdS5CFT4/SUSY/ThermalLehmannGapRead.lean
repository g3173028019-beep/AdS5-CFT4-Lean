import AdS5CFT4.SUSY.ThermalLehmannStrip
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The same actual time correlator can be read solely
from its positive gap-weight measure; the grouping is
justified by the true closed-strip absolute summability
rather than a formal rearrangement of Boltzmann sums. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology

def gapCell(d:Data)(ω:ℝ)(z:ℂ):ℂ:=(spectralMass d ω:ℂ)*Complex.exp (-Complex.I*z*(ω:ℂ))

lemma actual_gap_fiber_read(d:Data)(ω:ℝ)(z:ℂ):
    (∑'p:GapFiber d ω,cell d p.val z)=gapCell d ω z:=by
  unfold gapCell spectralMass
  rw [Complex.ofReal_tsum,←tsum_mul_right]
  apply tsum_congr
  intro p
  unfold cell phase
  rw [p.property]

theorem actual_gap_read(d:Data)(z:ℂ)(Z:closedStrip d z):
    Summable (fun ω=>‖gapCell d ω z‖) ∧
    correlator d z=∑'ω,gapCell d ω z:=by
  let E:(Σ ω:ℝ,GapFiber d ω)≃Pair:=Equiv.sigmaFiberEquiv (gap d)
  have A:Summable (fun p:(Σ ω:ℝ,GapFiber d ω)=>‖cell d p.2.val z‖):=
    E.summable_iff.mpr (actual_strip_absolute d z Z)
  have B:=(summable_sigma_of_nonneg (fun p:(Σ ω:ℝ,GapFiber d ω)=>norm_nonneg (cell d p.2.val z))).mp A
  constructor
  · apply B.2.of_nonneg_of_le (fun _=>norm_nonneg _) 
    intro ω
    rw [←actual_gap_fiber_read]
    exact norm_tsum_le_tsum_norm (B.1 ω)
  · unfold correlator
    have K:Summable (fun p:(Σ ω:ℝ,GapFiber d ω)=>cell d p.2.val z):=A.of_norm
    let f:Pair→ℂ:=fun p=>cell d p z
    have J0:(∑'p:(Σ ω:ℝ,GapFiber d ω),f (E p))=∑'p:Pair,f p:=E.tsum_eq f
    have J:(∑'p:(Σ ω:ℝ,GapFiber d ω),cell d p.2.val z)=∑'p:Pair,cell d p z:=J0
    rw [←J,K.tsum_sigma' (fun ω=>(B.1 ω).of_norm)]
    simp_rw [actual_gap_fiber_read]

#print axioms actual_gap_fiber_read
#print axioms actual_gap_read
end AdS5CFT4.SUSY.ThermalLehmann
