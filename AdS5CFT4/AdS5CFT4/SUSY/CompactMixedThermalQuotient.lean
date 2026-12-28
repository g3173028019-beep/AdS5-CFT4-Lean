import AdS5CFT4.SUSY.CompactMixedKernelSpectralCount
import AdS5CFT4.SUSY.CompactMixedHarmonicProjection
/-! Actual protected thermal multiplicity equals the codimension
of the literal relation cut, via measured harmonic projection.
Use rank-nullity directly rather than unfold the quotient type. -/
noncomputable section
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency true

lemma finite_end_rank_nullity{K V:Type*}[DivisionRing K][AddCommGroup V][Module K V][FiniteDimensional K V]
    (A:Module.End K V):Module.finrank K (LinearMap.range A)+Module.finrank K (LinearMap.ker A)=Module.finrank K V:=
  LinearMap.finrank_range_add_finrank_ker A

theorem actual_thermal_quotient_count{N:ℕ}(hN:0<N)(l:ℕ):
    Module.finrank ℂ (physicalCut N l)-Module.finrank ℂ (relationCut N l)=protectedCount N l:=by
  letI : FiniteDimensional ℂ (physicalCut N l):=actual_physical_cut_finite N l
  have E:=@finite_end_rank_nullity ℂ (physicalCut N l) inferInstance inferInstance inferInstance
    (actual_physical_cut_finite N l) (actualHarmonicProjection hN l)
  rw [actual_projection_range,actual_projection_kernel,actual_protected_count] at E
  omega

#print axioms actual_thermal_quotient_count
end AdS5CFT4.SUSY.CompactMixed
