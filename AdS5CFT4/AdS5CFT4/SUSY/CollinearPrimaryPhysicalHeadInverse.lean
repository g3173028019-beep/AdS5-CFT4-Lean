import AdS5CFT4.SUSY.CollinearCommonDescendantTable
import AdS5CFT4.SUSY.CollinearVisiblePrimaryInverse
/-! Primary inverse with no separately postulated common descendant
table. Physical input: actual shifted DO block read, strict long
dimension, absolute positive radial expansion, and positive measured
primary heads with pure level-zero primary spin. Universal normalized
descendants are recovered from the true common DO shape before the
previously verified primary inverse is applied. Zero-amplitude states
are not part of this positive measured support; no degeneracy
decomposition or full two-variable contour is inferred. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Complex Set Filter PositiveLightcone PositiveCrossing CrossedDO ComplexSpin RadialPrimary
open scoped Topology Classical

lemma actual_primaryPhase_zero_iff(p:PrimaryKey):
    primaryPhase p=0↔∃k:ℤ,((p.1-4-(p.2:ℝ))/2-2)=(k:ℝ):=by
  unfold primaryPhase
  simp only [mul_eq_zero,OfNat.ofNat_ne_zero,false_or,pow_eq_zero_iff (by decide :2≠0)]
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k,E⟩
    exact ⟨k,mul_left_cancel₀ Real.pi_ne_zero (by linarith only [E])⟩
  · rintro ⟨k,E⟩
    exact ⟨k,by rw [E,mul_comm]⟩

theorem actual_BRRCrossed_primary_OPE_inverse_from_heads
    {ι κ:Type*}[Countable ι][Countable κ](d:ι→PrimaryDatum)(e:κ→PrimaryDatum)
    (W:ShiftedLong d)(V:ShiftedLong e)(R:∀i,DOBlockRead (d i))(T:∀j,DOBlockRead (e j))
    (S:InteriorSummable (allModes d))(U:InteriorSummable (allModes e))
    (P:∀i,PhysicalPrimaryHead (d i))(Q:∀j,PhysicalPrimaryHead (e j))
    (H:∀m h:ℕ,brRComplexInversion d W R (sampleA m) (sampleA m/2) ((h:ℂ)+1)=
      brRComplexInversion e V T (sampleA m) (sampleA m/2) ((h:ℂ)+1)):
    ∀p:PrimaryKey,(¬∃k:ℤ,((p.1-4-(p.2:ℝ))/2-2)=(k:ℝ)) → rawPrimaryMeasure d p=rawPrimaryMeasure e p:=by
  obtain ⟨D,D0,F,G⟩:=actual_common_normalized_desc_table d e P Q W V R T S U
  intro p N
  exact actual_BRRCrossed_visible_primary_OPE_inverse d e W V R T S U D D0 F G H p
    (mt (actual_primaryPhase_zero_iff p).mp N)

#print axioms actual_primaryPhase_zero_iff
#print axioms actual_BRRCrossed_primary_OPE_inverse_from_heads
end AdS5CFT4.SUSY.CollinearVisible
