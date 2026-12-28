import AdS5CFT4.SUSY.ScalarComplexify
import AdS5CFT4.SUSY.ExteriorKernel

/-! # Exact kernel of the action on six real scalars
If an SU(4) matrix fixes all real scalar polarizations, complexification
forces it to fix every elementary exterior two-plane. Matrix entries then
force it to be ±1. In particular the scalar action is not faithful on SU(4),
even though a gaugino in the fundamental sees its minus sign.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar
open scoped Matrix

private theorem fixes_complex {U : RGroup} (h : ∀ z, rotateSix U z = z) (M : FourByFour)
    (hs : M.transpose = -M) : transform U M = M := by
  obtain ⟨⟨x,y⟩, hxy, _⟩ := skew_complexification hs
  have he (z : Three) : transform U (pack z) = pack z := by rw [← pack_rotate, h]
  rw [← hxy]
  change (U : FourByFour)*(pack x + Complex.I • pack y)*(U : FourByFour).transpose = _
  rw [Matrix.mul_add, mul_smul_comm, Matrix.add_mul, smul_mul_assoc]
  change transform U (pack x) + Complex.I • transform U (pack y) = _
  rw [he,he]; rfl

/-- Both real forms use the same arbitrary-invertible-matrix kernel theorem.
Only the complexification of the real representation differs. -/
theorem scalar_action_kernel (U : RGroup) :
    (∀ z, rotateSix U z = z) ↔ (U : FourByFour) = 1 ∨ (U : FourByFour) = -1 := by
  constructor
  · intro h
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
    exact (ExteriorKernel.kernel _ (hd ▸ isUnit_one)).mp (fixes_complex h)
  · rintro (h|h) z <;> apply pack_injective <;> rw [pack_rotate] <;> simp [transform,h]

#print axioms scalar_action_kernel
end AdS5CFT4.SUSY.Scalar
