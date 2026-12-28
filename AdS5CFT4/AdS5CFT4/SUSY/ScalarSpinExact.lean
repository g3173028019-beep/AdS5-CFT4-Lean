import AdS5CFT4.SUSY.ScalarChirality

/-! # Exact image and the two lifts of every internal SO(6) rotation
This statement concerns the matrix **groups**, not a separately claimed
topological universal-cover theorem. The chiral fundamental and the real six
are related by the actual SU(4) congruence, not just matching dimensions.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar

/-- The congruence image contains no determinant-minus-one isometry. Otherwise
composing it with a single mirror would give a proper isometry (which has a
lift), forcing the explicitly forbidden mirror itself to have a lift. -/
theorem actual_orientation (U : RGroup) : orientationDet (spinIsometry U) = 1 := by
  rcases orientation_sign (spinIsometry U) with hp|hm
  · exact hp
  · exfalso
    have hd : orientationDet (spinIsometry U * mirror referenceNormal) = 1 := by
      rw [orient_mul, hm, mirror_unit_det _ reference_unit]; norm_num
    obtain ⟨V, hV⟩ := covers_special_orthogonal _ hd
    apply reference_mirror_not_image (U⁻¹*V)
    rw [spinIsometry_mul, hV, ← mul_assoc, ← spinIsometry_mul, inv_mul_cancel, spinIsometry_one,
      one_mul]

theorem image_iff_special (φ : E6 ≃ₗᵢ[ℝ] E6) :
    (∃ U : RGroup, spinIsometry U = φ) ↔ orientationDet φ = 1 := by
  constructor
  · rintro ⟨U, rfl⟩; exact actual_orientation U
  · exact covers_special_orthogonal φ

def minusIdentity : RGroup := ⟨-(1 : FourByFour), Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
  apply Matrix.mem_unitaryGroup_iff.mpr
  simp, by norm_num [Matrix.det_neg]⟩⟩

theorem minusIdentity_ne : minusIdentity ≠ 1 := by
  intro he
  have h := congrArg (fun w : RGroup ↦ (w : FourByFour) 0 0) he
  change (-(1 : FourByFour)) 0 0 = (1 : FourByFour) 0 0 at h
  norm_num at h

theorem kernel_exact (U : RGroup) : spinIsometry U = 1 ↔ U = 1 ∨ U = minusIdentity := by
  have he : (∀z, rotateSix U z = z) ↔ spinIsometry U = 1 := by
    constructor
    · intro hz
      apply LinearIsometryEquiv.ext; intro x; apply coords.injective
      exact (spinIsometry_apply _ _).trans (hz _)
    · intro hh z
      have h := congrArg (fun f : E6 ≃ₗᵢ[ℝ] E6 ↦ coords (f (coords.symm z))) hh
      change coords (spinIsometry U (coords.symm z)) = coords (coords.symm z) at h
      simpa only [spinIsometry_apply, LinearEquiv.apply_symm_apply] using h
  rw [← he, scalar_action_kernel]
  constructor
  · rintro (h|h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem fiber_exact (U V : RGroup) :
    spinIsometry V = spinIsometry U ↔ V=U ∨ V=U*minusIdentity := by
  constructor
  · intro h
    have hk : spinIsometry (U⁻¹*V)=1 := by
      rw [spinIsometry_mul, h, ← spinIsometry_mul, inv_mul_cancel, spinIsometry_one]
    rcases (kernel_exact _).mp hk with hp|hm
    · left; calc V = U*(U⁻¹*V) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
                 _ = U := by rw [hp,mul_one]
    · right; calc V = U*(U⁻¹*V) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
                  _ = U*minusIdentity := by rw [hm]
  · rintro (rfl|rfl)
    · rfl
    · rw [spinIsometry_mul, (kernel_exact _).mpr (Or.inr rfl),mul_one]

/-- Exactly two distinct SU(4) matrices above each oriented isometry. -/
theorem exactly_two_lifts (φ : E6 ≃ₗᵢ[ℝ] E6) (hφ : orientationDet φ = 1) :
    ∃ U V : RGroup, U ≠ V ∧ ∀ W : RGroup, spinIsometry W = φ ↔ W=U ∨ W=V := by
  obtain ⟨U,rfl⟩ := covers_special_orthogonal _ hφ
  exact ⟨U,U*minusIdentity, fun h ↦ minusIdentity_ne
    ((mul_left_cancel (show U*minusIdentity = U*1 by simpa using h.symm))), fiber_exact U⟩

#print axioms actual_orientation
#print axioms exactly_two_lifts
end AdS5CFT4.SUSY.Scalar
