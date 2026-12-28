import AdS5CFT4.SUSY.PositiveCrossingEffectiveDimension
import AdS5CFT4.SUSY.RadialSpectralEffectiveError

/-! Actual error control for the finite-radius extraction
of the lowest long-primary dimension. The global reference
mass bound (<8) comes from the independently measured
physical stress crossing source, not an unspecified prior
constant. The needed isolation gap is the actual shifted
radial-energy support gap, including descendants. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Filter Set RadialSpectralInverse
open scoped Topology Classical

theorem actual_finite_radius_error {ι:Type*}(d:ι→Datum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun j=>weight (d j)*kernel (d j).gLow (d j).gHigh) (S2 c))
    (a δ:ℝ)(A:0<aggregateWeight d a)(D:0<δ)
    (gap:∀e,e≠a→aggregateWeight d e≠0→a+δ≤e):
    ∃i,0<weight (d i) ∧ a=(d i).dim+4 ∧
      ∀t>0,0≤effectiveDimension d t-(d i).dim ∧
        effectiveDimension d t-(d i).dim≤
          16*exp (-(t/2)*δ)/(t*aggregateWeight d a):=by
  have Z:∀e<a,aggregateWeight d e=0:=by
    intro e E
    by_contra H
    have J:=gap e E.ne H
    linarith
  obtain ⟨i,W,E⟩:=lowest_is_primary d hc cross A Z
  refine ⟨i,W,E,?_⟩
  intro t T
  have F:=physical_reference_norm d hc cross
  have L:=physical_reference_zero d
  have P:=actual_aggregate_nonneg d
  have M:=moment_pos (aggregateWeight d) P F L a A T
  have B:=effective_upper_bound (aggregateWeight d) P F L a Z T M
  have J:=actual_effective_gap_error (aggregateWeight d) P F L a δ A D gap T
  have H:(∑'e,aggregateWeight d e)<8:=by
    rw [(actual_aggregate_reference d hc cross).2]
    exact (actual_reference_cells d hc cross).2
  have Q:(∑'e,aggregateWeight d e)*errorFactor δ t/aggregateWeight d a≤
      8*errorFactor δ t/aggregateWeight d a:=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H.le (by unfold errorFactor;positivity)) A.le
  have K:8*errorFactor δ t/aggregateWeight d a=
      16*exp (-(t/2)*δ)/(t*aggregateWeight d a):=by
    unfold errorFactor
    field_simp [T.ne',A.ne']
    ring
  rw [K] at Q
  unfold effectiveDimension
  have HJ:=J.trans Q
  exact ⟨by linarith,by linarith⟩

#print axioms actual_finite_radius_error
end AdS5CFT4.SUSY.PositiveCrossing
