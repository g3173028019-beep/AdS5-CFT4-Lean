import AdS5CFT4.SUSY.CollinearVisibleJointInverse
/-! The genuine original collinear endpoint inversion data at the
specified countable physical wedge determines every dDisc-visible
radial left/right exponent aggregate. The reconstructed weights are
the literal interacting BRR long amplitudes multiplied by their
monodromy sine-square and original descendant coefficients; removing
the arbitrary fixed positive reference weight is exact. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Complex Set Filter PositiveLightcone PositiveCrossing CrossedDO ComplexSpin
open scoped Topology Classical

def rawModeGroup{ι:Type*}(q:ι→Mode)(l r:ℝ):ℝ:=∑'i,if (q i).left=l ∧ (q i).right=r then (q i).weight else 0

lemma actual_mode_group_normalization{ι:Type*}(q:ι→Mode)(l r:ℝ):
    actualModeGroup q l r=(leftRef^l*rightRef^r)*rawModeGroup q l r:=by
  unfold actualModeGroup rawModeGroup
  rw [←tsum_mul_left]
  apply tsum_congr
  intro i
  by_cases E:(q i).left=l ∧ (q i).right=r
  · simp [modeRefWeight,E.1,E.2]
    ring
  · simp [E]

lemma actual_raw_mode_group_outside{ι:Type*}(q:ι→Mode)(T:PositiveTwist q)(l r:ℝ)(N:¬(0<l ∧ 0<r)):
    rawModeGroup q l r=0:=by
  unfold rawModeGroup
  have E(i:ι):(if (q i).left=l ∧ (q i).right=r then (q i).weight else 0)=0:=by
    split_ifs with J
    · by_contra H
      have P:=T i H
      exact N (by simpa [J.1,J.2] using P)
    · rfl
  simp_rw [E]
  simp

theorem actual_BRRCrossed_visible_radial_aggregate_inverse
    {ι κ:Type*}[Countable ι][Countable κ](d:ι→PrimaryDatum)(e:κ→PrimaryDatum)
    (W:ShiftedLong d)(V:ShiftedLong e)(R:∀i,DOBlockRead (d i))(T:∀j,DOBlockRead (e j))
    (S:InteriorSummable (allModes d))(U:InteriorSummable (allModes e))
    (H:∀m h:ℕ,brRComplexInversion d W R (sampleA m) (sampleA m/2) ((h:ℂ)+1)=
      brRComplexInversion e V T (sampleA m) (sampleA m/2) ((h:ℂ)+1)):
    ∀l r:ℝ,rawModeGroup (visibleModes d) l r=rawModeGroup (visibleModes e) l r:=by
  have E(n m:ℕ):lcSum (visibleModes d) (sampleX n m) (sampleA m)=
      lcSum (visibleModes e) (sampleX n m) (sampleA m):=by
    obtain ⟨B,BA,P⟩:=actual_sample_endpoint_wedge n m
    exact actual_visible_pointwise_inverse d e W V R T S U (sampleA m) (sampleA m/2)
      (actual_sampleA_unit m) B BA (H m) (sampleX n m) P
  have J:=actual_joint_radial_mode_inverse (visibleModes d) (visibleModes e)
    (physical_modes_positive _) (physical_modes_positive _)
    (physical_modes_twist _) (physical_modes_twist _)
    (actual_visible_summable d S) (actual_visible_summable e U) E
  intro l r
  by_cases Q:0<l ∧ 0<r
  · have K:=J l r Q.1 Q.2
    rw [actual_mode_group_normalization,actual_mode_group_normalization] at K
    exact mul_left_cancel₀ (show leftRef^l*rightRef^r≠0 by unfold leftRef rightRef;positivity) K
  · rw [actual_raw_mode_group_outside (visibleModes d) (physical_modes_twist _) _ _ Q,
        actual_raw_mode_group_outside (visibleModes e) (physical_modes_twist _) _ _ Q]

/-- A phase zero remains genuinely invisible: every radial cell of that
original primary has zero reconstructed coefficient. -/
lemma actual_phase_zero_invisible(d:PrimaryDatum)(P:brRPhase d=0)(i:InnerCell):
    (primaryMode (visibleDatum d) i).weight=0:=by
  unfold primaryMode visibleDatum
  dsimp only
  rw [P,zero_mul]
  split_ifs <;> simp

#print axioms actual_BRRCrossed_visible_radial_aggregate_inverse
#print axioms actual_phase_zero_invisible
end AdS5CFT4.SUSY.CollinearVisible
