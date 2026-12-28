import AdS5CFT4.Localization.BetaInvariantProjector
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
/-! The projector reduction applies to every actual common invariant
subspace of the standard finite-color Hermitian space. Construct its
orthogonal projection in the standard orthonormal color basis,
verify the actual matrix invariance equation, and transport the
proved vanishing reverse block back to the true subspace. -/
noncomputable section
open Matrix Module LinearMap
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.BetaMoment

abbrev ColorSpace(d:ℕ):=EuclideanSpace ℂ (Fin d)
def matrixCoordinates(d:ℕ):Module.End ℂ (ColorSpace d) ≃⋆ₐ[ℂ] MatC d:=
    LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin d) ℂ)

theorem actual_standard_coordinates(d:ℕ)(A:MatC d):
    (matrixCoordinates d).symm A=A.toEuclideanLin:=by
  rfl

def orthMatrix{d:ℕ}(W:Submodule ℂ (ColorSpace d)):MatC d:=
    matrixCoordinates d (W.starProjection : Module.End ℂ (ColorSpace d))

theorem orthMatrix_proj{d:ℕ}(W:Submodule ℂ (ColorSpace d)):
    (orthMatrix W).IsHermitian ∧ orthMatrix W*orthMatrix W=orthMatrix W:=by
  let p:Module.End ℂ (ColorSpace d):=W.starProjection
  let C:=matrixCoordinates d
  change (C p).IsHermitian ∧ C p*C p=C p
  have H:star p=p:=by
    change p.adjoint=p
    exact W.starProjection_isSymmetric.adjoint_eq
  constructor
  · change (C p)ᴴ=C p
    rw [←Matrix.star_eq_conjTranspose,←map_star,H]
  · rw [←map_mul]
    congr 1
    apply LinearMap.ext
    intro v
    change W.starProjection (W.starProjection v)=W.starProjection v
    exact W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem v)

theorem orthMatrix_invariance{d m:ℕ}(W:Submodule ℂ (ColorSpace d))(A:Fin m → MatC d)
    (H:∀r v,v∈W → (A r).toEuclideanLin v∈W):
    ∀r,(1-orthMatrix W)*A r*orthMatrix W=0:=by
  intro r
  let C:=matrixCoordinates d
  apply C.symm.injective
  simp only [map_mul,map_sub,map_one,map_zero]
  change (1-C.symm (orthMatrix W))*
      (C.symm (A r))*(C.symm (orthMatrix W))=0
  have CP:C.symm (orthMatrix W)=(W.starProjection : Module.End ℂ (ColorSpace d)):=by
    unfold orthMatrix C
    exact StarAlgEquiv.symm_apply_apply _ _
  rw [CP,actual_standard_coordinates]
  apply LinearMap.ext
  intro v
  have M:=H r (W.starProjection v) (W.starProjection_apply_mem v)
  have E:=W.starProjection_eq_self_iff.mpr M
  change (A r).toEuclideanLin (W.starProjection v)-
    W.starProjection ((A r).toEuclideanLin (W.starProjection v))=0
  rw [E,sub_self]

theorem actual_orthogonal_complement{d m:ℕ}(W:Submodule ℂ (ColorSpace d))(A:Fin m → MatC d)
    (D:normalMoment A=0)(H:∀r v,v∈W → (A r).toEuclideanLin v∈W):
    ∀r v,v∈Wᗮ → (A r).toEuclideanLin v∈Wᗮ:=by
  have P:=orthMatrix_proj W
  have C:=actual_projector_reduces (orthMatrix W) P.1 P.2 A D (orthMatrix_invariance W A H)
  intro r v V
  have E:=congrArg (matrixCoordinates d).symm (C r).eq
  simp only [orthMatrix,map_mul,StarAlgEquiv.symm_apply_apply] at E
  rw [actual_standard_coordinates] at E
  have T:=congrArg (fun B:Module.End ℂ (ColorSpace d)=>B v) E
  change W.starProjection ((A r).toEuclideanLin v)=(A r).toEuclideanLin (W.starProjection v) at T
  rw [W.starProjection_apply_eq_zero_iff.mpr V,map_zero] at T
  exact W.starProjection_apply_eq_zero_iff.mp T

#print axioms orthMatrix_proj
#print axioms actual_orthogonal_complement
end AdS5CFT4.Localization.BetaMoment
