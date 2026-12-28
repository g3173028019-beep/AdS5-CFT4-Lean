import AdS5CFT4.SUSY.ConformalCone

/-! # P, K, D and Lorentz generators on the actual six ambient coordinates
These are real linear transformations. Their commutators act simultaneously
on the AdS isometry and projective conformal constructions above. In this
convention D X=(−X⁺,0,X⁻); hence [D,P]=P and [Pₐ,Kᵦ]=2(η(a,b)D+Mₐᵦ).
-/
noncomputable section
namespace AdS5CFT4.SUSY.Conformal
abbrev AEnd := Module.End ℝ Ambient

private def lower (a : Vec) : Vec →ₗ[ℝ] ℝ where
  toFun := dot a
  map_add' _ _ := dot_add_right _ _ _
  map_smul' _ _ := dot_smul_right _ _ _

private def plusCoord : Ambient →ₗ[ℝ] ℝ := LinearMap.fst _ _ _
private def midCoord : Ambient →ₗ[ℝ] Vec := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
private def minusCoord : Ambient →ₗ[ℝ] ℝ := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

def pGen (a : Vec) : AEnd := LinearMap.prod 0
  ((plusCoord.smulRight a).prod ( (2:ℝ) • ((lower a).comp midCoord)))
def kGen (b : Vec) : AEnd := LinearMap.prod ( (2:ℝ) • ((lower b).comp midCoord))
  ((minusCoord.smulRight b).prod 0)
def dGen : AEnd := (-plusCoord).prod ((0 : Ambient →ₗ[ℝ] Vec).prod minusCoord)
def mGen (a b : Vec) : AEnd := LinearMap.prod 0
  ((((lower b).comp midCoord).smulRight a - ((lower a).comp midCoord).smulRight b).prod 0)

@[simp] theorem p_apply (a : Vec) (X : Ambient) :
    pGen a X = (0, X.1 • a, 2*dot a X.2.1) := rfl
@[simp] theorem k_apply (a : Vec) (X : Ambient) :
    kGen a X = (2*dot a X.2.1, X.2.2 • a, 0) := rfl
@[simp] theorem d_apply (X : Ambient) : dGen X = (-X.1,0,X.2.2) := rfl
@[simp] theorem m_apply (a b : Vec) (X : Ambient) :
    mGen a b X = (0, dot b X.2.1 • a - dot a X.2.1 • b, 0) := rfl

def comm (a b : AEnd) := a.comp b - b.comp a
@[simp] theorem comm_apply (a b : AEnd) (X : Ambient) : comm a b X=a (b X)-b (a X) := rfl

private theorem eq_by_coords {X Y : Ambient} (a : X.1=Y.1)
    (b : ∀i, X.2.1 i=Y.2.1 i) (c : X.2.2=Y.2.2) : X=Y :=
  Prod.ext a (Prod.ext (funext b) c)

theorem pp_zero (a b : Vec) : comm (pGen a) (pGen b)=0 := by
  apply LinearMap.ext; intro X
  apply eq_by_coords <;> simp [dot_symm a b]

theorem kk_zero (a b : Vec) : comm (kGen a) (kGen b)=0 := by
  apply LinearMap.ext; intro X
  apply eq_by_coords <;> simp [dot_symm a b]

theorem dp (a : Vec) : comm dGen (pGen a) = pGen a := by
  apply LinearMap.ext; intro X
  apply eq_by_coords <;> simp
theorem dk (b : Vec) : comm dGen (kGen b) = -kGen b := by
  apply LinearMap.ext; intro X
  apply eq_by_coords <;> simp

theorem pk (a b : Vec) : comm (pGen a) (kGen b) = (2 : ℝ) • (dot a b • dGen + mGen a b) := by
  apply LinearMap.ext; intro X
  apply eq_by_coords
  · simp [smul_eq_mul,dot_symm b a]; ring
  · intro j; simp [smul_eq_mul]; ring
  · simp [smul_eq_mul]; ring

theorem dm (a b : Vec) : comm dGen (mGen a b)=0 := by
  apply LinearMap.ext; intro X
  apply eq_by_coords <;> simp

/-- The finite boundary translations are the degree-two exponential of the
specific nilpotent generator, not a second unrelated affine definition. -/
theorem finite_translation (a : Vec) (t : ℝ) (X : Ambient) :
    translate (t • a) X = X + t • pGen a X + (t^2/2) • pGen a (pGen a X) := by
  apply eq_by_coords
  · simp [translate]
  · intro j; simp [translate, smul_eq_mul]; ring
  · simp [translate, smul_eq_mul]; ring

theorem finite_special (a : Vec) (t : ℝ) (X : Ambient) :
    special (t • a) X = X + t • kGen a X + (t^2/2) • kGen a (kGen a X) := by
  apply eq_by_coords
  · simp [special,invert,translate,smul_eq_mul]; ring
  · intro j; simp [special,invert,translate,smul_eq_mul]; ring
  · simp [special,invert,translate]

#print axioms pk
#print axioms finite_translation
#print axioms finite_special
end AdS5CFT4.SUSY.Conformal
