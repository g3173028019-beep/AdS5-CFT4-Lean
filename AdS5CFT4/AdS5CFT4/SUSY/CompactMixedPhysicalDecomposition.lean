import AdS5CFT4.SUSY.CompactMixedPhysicalCut
/-! Isolate rank-nullity from elaborator unfolding of the actual
large finite-color operator. The disjointness and finite physical
dimension are actual, separately verified inputs. -/
noncomputable section
namespace AdS5CFT4.SUSY.CompactMixed

theorem finite_end_disjoint_decomposition {K V:Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A:Module.End K V)(h:Disjoint (LinearMap.ker A) (LinearMap.range A)):
    LinearMap.ker A ⊔ LinearMap.range A=⊤:=by
  have d:Module.finrank K V≤Module.finrank K (LinearMap.ker A)+Module.finrank K (LinearMap.range A):=by
    rw [add_comm,LinearMap.finrank_range_add_finrank_ker]
  exact Submodule.eq_top_of_disjoint _ _ d h

theorem physical_ker_range_complete{N:ℕ}(hN:0<N)(l:ℕ):
    LinearMap.ker (physicalH N l) ⊔ LinearMap.range (physicalH N l)=⊤:=by
  letI : FiniteDimensional ℂ (physicalCut N l):=actual_physical_cut_finite N l
  exact @finite_end_disjoint_decomposition ℂ (physicalCut N l) inferInstance inferInstance
    inferInstance (actual_physical_cut_finite N l) (physicalH N l) (physical_ker_range_disjoint hN l)

#print axioms finite_end_disjoint_decomposition
#print axioms physical_ker_range_complete
end AdS5CFT4.SUSY.CompactMixed
