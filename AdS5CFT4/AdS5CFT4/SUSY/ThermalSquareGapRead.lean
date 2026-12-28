import AdS5CFT4.SUSY.ThermalSquareAverage

/-! The actual mean-square fluctuation floor is the
sum of SQUARES OF AGGREGATE equal-gap masses, not the
sum of individual transition squares. The grouping
is a genuine countable positive Fubini computation,
including exact degeneracies. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Filter Set
open scoped Topology

def connectedGapMass(d:Data)(ν:ℝ):ℝ:=∑'p:GapFiber d ν,nonzeroTransition d p.val

lemma connectedGapMass_nonneg(d:Data)(ν:ℝ):0≤connectedGapMass d ν:=
  tsum_nonneg (fun p=>nonzeroTransition_nonneg d p.val)

theorem actual_connected_gap_read(d:Data)(ν:ℝ):
    connectedGapMass d ν=if ν=0 then 0 else exp (-d.beta*ν/2)*spectralMass d ν:=by
  unfold connectedGapMass spectralMass
  by_cases N:ν=0
  · rw [if_pos N]
    have E(p:GapFiber d ν):nonzeroTransition d p.val=0:=by simp [nonzeroTransition,p.property,N]
    simp_rw [E,tsum_zero]
  · rw [if_neg N,←tsum_mul_left]
    apply tsum_congr
    intro p
    simp [nonzeroTransition,midWeight,p.property,N,mul_comm]

lemma actual_matched_row(d:Data)(p:Pair):
    (∑'q:Pair,matchedWeight d (p,q))=nonzeroTransition d p*connectedGapMass d (gap d p):=by
  unfold connectedGapMass
  have J:(∑'q:Pair,if gap d q=gap d p then nonzeroTransition d q else 0)=
      (∑'q:GapFiber d (gap d p),nonzeroTransition d q.val):=by
    change _=(∑'q:({q:Pair|gap d q=gap d p}:Set Pair),nonzeroTransition d q.val)
    exact (tsum_subtype {q:Pair|gap d q=gap d p} (nonzeroTransition d)).symm
  rw [←J,←tsum_mul_left]
  apply tsum_congr
  intro q
  by_cases H:gap d q=gap d p
  · simp [matchedWeight,stationaryWave,doubleWeight,differenceFreq,H]
  · have K:gap d p-gap d q≠0:=sub_ne_zero.mpr (Ne.symm H)
    simp [matchedWeight,stationaryWave,doubleWeight,differenceFreq,H,K]

theorem actual_grouped_fluctuation_floor(d:Data):
    (∑'p,matchedWeight d p)=∑'ν,(connectedGapMass d ν)^2:=by
  have B:=(summable_prod_of_nonneg (matchedWeight_nonneg d)).mp (matchedWeight_summable d)
  rw [(matchedWeight_summable d).tsum_prod' B.1]
  simp_rw [actual_matched_row]
  have S:Summable (fun p:Pair=>nonzeroTransition d p*connectedGapMass d (gap d p)):=by
    simpa only [actual_matched_row] using B.2
  have H:=RadialSpectralInverse.group_sum (gap d)
      (fun p=>nonzeroTransition d p*connectedGapMass d (gap d p)) S
      (fun p=>mul_nonneg (nonzeroTransition_nonneg d p) (connectedGapMass_nonneg d _))
  rw [←H.2]
  apply tsum_congr
  intro ν
  change (∑'p:GapFiber d ν,nonzeroTransition d p.val*connectedGapMass d (gap d p.val))=_
  simp_rw [show ∀p:GapFiber d ν,gap d p.val=ν from fun p=>p.property]
  rw [tsum_mul_right,←show connectedGapMass d ν=(∑'p:GapFiber d ν,nonzeroTransition d p.val) from rfl,pow_two]

theorem actual_thermal_connected_mean_square(d:Data):
    Tendsto (fluctuation d) atTop (𝓝 (∑'ν,(connectedGapMass d ν)^2)):=by
  rw [←actual_grouped_fluctuation_floor]
  exact actual_fluctuation_floor d

#print axioms actual_connected_gap_read
#print axioms actual_grouped_fluctuation_floor
#print axioms actual_thermal_connected_mean_square
end AdS5CFT4.SUSY.ThermalLehmann
