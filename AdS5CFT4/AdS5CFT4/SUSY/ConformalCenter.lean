import AdS5CFT4.SUSY.ConformalKernel
import AdS5CFT4.SUSY.ProjectiveFrame

/-! # Two different central kernels: bulk vectors versus unoriented boundary rays
SU(2,2) elements ±1 fix every ambient vector; ±i1 act on every vector by
minus the identity. All four, and only those four, fix every projective
boundary ray. This is not a claim about the universal cover in global time. -/
noncomputable section
namespace AdS5CFT4.SUSY.ProjectiveSix
open scoped Matrix
open AdS5CFT4.SUSY.Conformal
open AdS5CFT4.SUSY.Scalar

theorem central_i_special {A : FourByFour} (h : Special22 A) : Special22 (Complex.I • A) := by
  constructor
  · simp [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        Complex.star_def,h.1]
  · rw [Matrix.det_smul,h.2]
    norm_num [Fintype.card_fin,show (4:ℕ)=2+2 by decide,pow_add]

private theorem transform_i (A M : FourByFour) :
    transform (Complex.I • A) M= -transform A M := by
  simp [transform,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem bulk_i (A : FourByFour) (X : Ambient) : bulk (Complex.I • A) X= -bulk A X := by
  simp only [bulk_apply,action22,transform_i,map_neg]
  exact ambientEquiv.symm.map_neg _

def fourthCenter (A : FourByFour) : Prop :=
  A=1 ∨ A= -1 ∨ A=Complex.I • (1:FourByFour) ∨ A=Complex.I • (-1:FourByFour)

/-- Only seven finite Minkowski rays were needed for necessity. The result
holds on all projective boundary rays; the affine statement avoids assuming
a point-at-infinity construction. Both signs of ray scalings are allowed. -/
theorem boundary_kernel {A : FourByFour} (ha : Special22 A) :
    (∀x : Vec, sameRay (boundary x) (bulk A (boundary x))) ↔ fourthCenter A := by
  constructor
  · intro fix
    rcases rays_force_sign ha fix with pos|neg
    · rcases (kernel22 ha).mp pos with e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · have hf : ∀X,bulk (Complex.I • A) X=X := by intro X; rw [bulk_i,neg,neg_neg]
      rcases (kernel22 (central_i_special ha)).mp hf with up|um
      · right;right;right
        calc
          A=(-Complex.I) • (Complex.I • A) := by simp [smul_smul]
          _ = _ := by rw [up]; simp
      · right;right;left
        calc
          A=(-Complex.I) • (Complex.I • A) := by simp [smul_smul]
          _ = _ := by rw [um]; simp
  · intro hc
    rcases hc with rfl|rfl|rfl|rfl <;> intro x
    · exact ⟨1,one_ne_zero,by simp [bulk_one]⟩
    · exact ⟨1,one_ne_zero,by simp [bulk_apply,action22,transform,read_pack22,ambient_compact]⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by rw [bulk_i,bulk_one,neg_one_smul]⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by rw [bulk_i,neg_one_smul]; simp [bulk_apply,action22,transform,read_pack22,ambient_compact]⟩

theorem all_rays_kernel {A : FourByFour} (ha : Special22 A) :
    (∀X : Ambient, X∈cone → sameRay X (bulk A X)) ↔ fourthCenter A := by
  constructor
  · exact fun h ↦ (boundary_kernel ha).mp fun x ↦ h (boundary x) (boundary_null x)
  · rintro (rfl|rfl|rfl|rfl) X hx
    · exact ⟨1,one_ne_zero,by simp [bulk_one]⟩
    · exact ⟨1,one_ne_zero,by simp [bulk_apply,action22,transform,read_pack22,ambient_compact]⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by rw [bulk_i,bulk_one,neg_one_smul]⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by rw [bulk_i,neg_one_smul]; simp [bulk_apply,action22,transform,read_pack22,ambient_compact]⟩

#print axioms boundary_kernel
#print axioms all_rays_kernel
end AdS5CFT4.SUSY.ProjectiveSix
