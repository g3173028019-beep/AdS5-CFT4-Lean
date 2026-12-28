import AdS5CFT4.SUSY.TwistorBoundary
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Twistor incidence is precisely null separation in four dimensions
An intersection is not assumed to be a light ray: it is a nonzero vector
common to two concrete planes in the four-complex-dimensional twistor space.
Injective graph parametrization and the determinant of a true Weyl bispinor
identify this geometric incidence with the signed Minkowski interval. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super
open scoped Matrix
open AdS5CFT4.SUSY.Conformal

def coords (X : Bispinor) : Vec :=
  ![((X 0 0).re+(X 1 1).re)/2,(X 0 1).re,-(X 0 1).im,((X 0 0).re-(X 1 1).re)/2]

theorem coords_sigma (x : Vec) : coords (sigma x)=x := by
  funext i; fin_cases i <;> simp [coords,sigma,pauli,Complex.mul_re,Complex.mul_im] <;> ring

theorem sigma_coords {X : Bispinor} (herm : Xᴴ=X) : sigma (coords X)=X := by
  have ec (i j : Fin 2) : star (X j i)=X i j := congrFun (congrFun herm i) j
  have e0 := congrArg Complex.im (ec 0 0)
  have e1 := congrArg Complex.im (ec 1 1)
  have er := congrArg Complex.re (ec 1 0)
  have ei := congrArg Complex.im (ec 1 0)
  simp [Complex.star_def] at e0 e1 er ei
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [sigma,pauli,coords,Complex.mul_re,Complex.mul_im] <;> linarith

theorem sigma_sub (x y : Vec) : sigma (x-y)=sigma x-sigma y := by
  have hn : sigma (-y) = -sigma y := by simpa using sigma_scale (-1) y
  rw [sub_eq_add_neg,sub_eq_add_neg,sigma_add,hn]

theorem graph_gram (X : Bispinor) : (graph X)ᴴ*H*graph X=Complex.I • (X-Xᴴ) := by
  simp [graph,H,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows,Matrix.conjTranspose_smul,
    Complex.star_def,smul_sub]; abel

theorem isotropic_iff_minkowski (X : Bispinor) :
    (graph X)ᴴ*H*graph X=0 ↔ ∃! x : Vec, sigma x=X := by
  rw [graph_gram,smul_eq_zero]
  constructor
  · intro h
    have eq := sub_eq_zero.mp (h.resolve_left Complex.I_ne_zero)
    refine ⟨coords X,sigma_coords eq.symm,?_⟩
    intro y hy
    rw [← hy,coords_sigma]
  · rintro ⟨x,hx,-⟩
    exact Or.inr (by rw [← hx,sigma_herm,sub_self])

def twPoint (X : Bispinor) : Set (T4→ℂ) := Set.range ((graph X).mulVec)

@[simp] theorem graph_low (X : Bispinor) (u : Weyl) (i : S2) :
    (graph X *ᵥ u) (.inr i)=u i := by simp [graph,Sum.elim]
@[simp] theorem graph_high (X : Bispinor) (u : Weyl) (i : S2) :
    (graph X *ᵥ u) (.inl i)=Complex.I*(X *ᵥ u) i := by
  simp [graph,Matrix.smul_mulVec,Sum.elim]

theorem twistor_coincidence (X Y : Bispinor) :
    (∃ T : T4→ℂ, T≠0 ∧ T∈twPoint X ∧ T∈twPoint Y) ↔ (X-Y).det=0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨T,ht,⟨u,eu⟩,⟨v,ev⟩⟩
    have vv : u=v := by
      funext i; simpa using congrFun (eu.trans ev.symm) (.inr i)
    subst v
    have hu : u≠0 := by rintro rfl; apply ht; simpa using eu.symm
    refine ⟨u,hu,?_⟩
    rw [Matrix.sub_mulVec,sub_eq_zero]
    funext i
    have up := congrFun (eu.trans ev.symm) (.inl i)
    simpa using up
  · rintro ⟨u,hu,h⟩
    rw [Matrix.sub_mulVec,sub_eq_zero] at h
    use graph X *ᵥ u
    refine ⟨?_,⟨u,rfl⟩,⟨u,?_⟩⟩
    · intro z; apply hu; funext i; simpa using congrFun z (.inr i)
    · funext i; rcases i with i|i <;> simp [h]

/-- Two spacetime points are lightlike separated iff their twistor two-planes
intersect nontrivially. The coincident endpoint is included on both sides. -/
theorem null_iff_incident (x y : Vec) : dot (x-y) (x-y)=0 ↔
    ∃ T : T4→ℂ, T≠0 ∧ T∈twPoint (sigma x) ∧ T∈twPoint (sigma y) := by
  rw [twistor_coincidence,← sigma_sub,sigma_det]
  simp

#print axioms isotropic_iff_minkowski
#print axioms null_iff_incident
end AdS5CFT4.SUSY.Super
