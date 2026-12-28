import AdS5CFT4.SUSY.ConformalReal
import AdS5CFT4.SUSY.ConformalCone

/-! # From SU(2,2) to actual linear bulk isometries of the AdS₅ hyperboloid
The exterior-square action on the indefinite real form is transported by an
explicit real-linear change of six coordinates. It is a group action by
invertible linear transformations, with no field equations or duality assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.ProjectiveSix
open scoped Matrix
open AdS5CFT4.SUSY.Scalar
open AdS5CFT4.SUSY.Conformal

def compactCoords (X : Ambient) : Three := ![
  (↑((X.1+X.2.2)/2):ℂ)+Complex.I*(X.2.1 0:ℂ),
  (X.2.1 2:ℂ)+Complex.I*(X.2.1 1:ℂ),
  (↑((X.2.2-X.1)/2):ℂ)-Complex.I*(X.2.1 3:ℂ)]

def ambientCoords (z : Three) : Ambient :=
  ((z 0).re-(z 2).re,![(z 0).im,(z 1).im,(z 1).re,-(z 2).im],(z 0).re+(z 2).re)

theorem ambient_compact (X : Ambient) : ambientCoords (compactCoords X)=X := by
  apply Prod.ext
  · simp [ambientCoords,compactCoords,Complex.mul_re]; ring
  apply Prod.ext
  · funext i; fin_cases i <;> simp [ambientCoords,compactCoords,Complex.mul_re,Complex.mul_im]
  · simp [ambientCoords,compactCoords,Complex.mul_re]; ring

theorem compact_ambient (z : Three) : compactCoords (ambientCoords z)=z := by
  funext i; fin_cases i <;> apply Complex.ext <;>
    simp [ambientCoords,compactCoords,Complex.mul_re,Complex.mul_im] <;> ring

theorem ambient_signature (X : Ambient) : signature24 (compactCoords X)= -form X := by
  simp [compactCoords,signature24,form,dot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring

def ambientEquiv : Ambient ≃ₗ[ℝ] Three where
  toFun := compactCoords
  invFun := ambientCoords
  left_inv := ambient_compact
  right_inv := compact_ambient
  map_add' x y := by
    funext i; fin_cases i <;> simp [compactCoords] <;> ring
  map_smul' r X := by
    funext i; fin_cases i <;> simp [compactCoords,smul_eq_mul,Complex.real_smul] <;> push_cast <;> ring

def pack22Lin : Three →ₗ[ℝ] FourByFour where
  toFun := pack22
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [pack22] <;> abel
  map_smul' r x := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [pack22,Complex.real_smul,smul_eq_mul,Complex.star_def]

def actLin (A : FourByFour) : Three →ₗ[ℝ] Three :=
  readThree.comp ((LinearMap.mulRight ℝ A.transpose).comp ((LinearMap.mulLeft ℝ A).comp pack22Lin))

def bulk (A : FourByFour) : Ambient →ₗ[ℝ] Ambient :=
  (ambientEquiv.symm.toLinearMap.comp (actLin A)).comp ambientEquiv.toLinearMap

theorem bulk_apply (A : FourByFour) (X : Ambient) :
    bulk A X=ambientCoords (action22 A (compactCoords X)) := rfl

theorem spin_bulk_isometry {A : FourByFour} (ha : Special22 A) (X : Ambient) :
    form (bulk A X)=form X := by
  have e := ambient_signature (bulk A X)
  rw [bulk_apply,compact_ambient,isometry22 ha,ambient_signature] at e
  rw [bulk_apply]; exact neg_inj.mp e.symm

theorem bulk_one (X : Ambient) : bulk 1 X=X := by
  simp [bulk_apply,action22,transform,read_pack22,ambient_compact]

theorem bulk_mul (A B : FourByFour) (hb : Special22 B) (X : Ambient) :
    bulk (A*B) X=bulk A (bulk B X) := by
  simp only [bulk_apply,compact_ambient]
  apply congrArg ambientCoords
  unfold action22
  rw [show pack22 (readThree (transform B (pack22 (compactCoords X))))=
    transform B (pack22 (compactCoords X)) from genuine_action hb _]
  simp [transform,Matrix.transpose_mul,Matrix.mul_assoc]

theorem special_inverse {A : FourByFour} (ha : Special22 A) : Special22 A⁻¹ := by
  have hd : IsUnit A.det := ha.2 ▸ isUnit_one
  constructor
  · calc
      A⁻¹ᴴ*H4*A⁻¹=A⁻¹ᴴ*(Aᴴ*H4*A)*A⁻¹ := by rw [ha.1]
      _ = (A*A⁻¹)ᴴ*H4*(A*A⁻¹) := by simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = H4 := by rw [Matrix.mul_nonsing_inv _ hd]; simp
  · rw [Matrix.det_nonsing_inv,ha.2]; simp

def bulkEquiv (A : FourByFour) (ha : Special22 A) : Ambient ≃ₗ[ℝ] Ambient :=
  LinearEquiv.ofLinearMap (bulk A) (bulk A⁻¹)
    (by apply LinearMap.ext; intro X
        change bulk A (bulk A⁻¹ X)=X
        rw [← bulk_mul A A⁻¹ (special_inverse ha),Matrix.mul_nonsing_inv _ (ha.2 ▸ isUnit_one),bulk_one])
    (by apply LinearMap.ext; intro X
        change bulk A⁻¹ (bulk A X)=X
        rw [← bulk_mul A⁻¹ A ha,Matrix.nonsing_inv_mul _ (ha.2 ▸ isUnit_one),bulk_one])

/-- A genuine invertible AdS₅ bulk isometry at every radius, and an
invertible action on the projectivized null rays bounding the same space. -/
theorem bulk_ads_cone {A : FourByFour} (ha : Special22 A) (L : ℝ) (X : Ambient) :
    (bulk A X∈ads L ↔ X∈ads L) ∧ (bulk A X∈cone ↔ X∈cone) := by
  have hz : bulk A X=0 ↔ X=0 := (bulkEquiv A ha).map_eq_zero_iff
  change (form (bulk A X)= -L^2 ↔ form X= -L^2) ∧ (form (bulk A X)=0 ∧ bulk A X≠0 ↔ form X=0 ∧ X≠0)
  rw [spin_bulk_isometry ha]; exact ⟨Iff.rfl,and_congr Iff.rfl (not_congr hz)⟩

theorem respects_rays (A : FourByFour) {X Y : Ambient} (h : sameRay X Y) :
    sameRay (bulk A X) (bulk A Y) := by
  obtain ⟨r,hr,rfl⟩ := h
  exact ⟨r,hr,map_smul _ _ _⟩

#print axioms bulkEquiv
#print axioms bulk_ads_cone
end AdS5CFT4.SUSY.ProjectiveSix
