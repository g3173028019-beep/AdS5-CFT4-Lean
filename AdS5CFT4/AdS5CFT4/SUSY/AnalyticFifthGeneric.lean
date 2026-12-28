import AdS5CFT4.SUSY.AnalyticFifthLambda4
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
/-! At generic first four bosonic points, the actual fifth
odd quotient has dimension eight over the coefficient field.
Both λ and π orbit kernels are the original actual 32
directions. The fifth point can be arbitrary separated
bosonic data; this need not solve higher Ward orders.
-/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.AnalyticWard.Five
open AnalyticWard
variable {R:Type*}[Field R]
def pairResidual(x y:Points R)(X Y:M2 R):
 (Block R×Block R)→ₗ[R](EndVec R×EndVec R):=
 (residual x y X Y).prodMap (residual y x Y X)
theorem pair_surjective(x y:Points R)(X Y:M2 R):
 Function.Surjective (pairResidual x y X Y):=by
 rintro ⟨p,q⟩
 exact ⟨((0,p),(0,q)),Prod.ext (residual_on_last _ _ _ _ _) (residual_on_last _ _ _ _ _)⟩
theorem actual_pair_kernel(x y:Points R)(X Y:M2 R)
 (h:(orbitMatrix x y).det≠0)(g:(orbitMatrix y x).det≠0)(v:Block R×Block R):
 v∈LinearMap.ker (pairResidual x y X Y)↔∃u:Params R×Params R,
   (orbit5 x y X Y u.1,orbit5 y x Y X u.2)=v:=
 full_odd_residual x y X Y h g v
theorem actual_quotient_dim(x y:Points R)(X Y:M2 R):
 Module.finrank R ((Block R×Block R)⧸ (LinearMap.ker (pairResidual x y X Y)))=8:=by
 rw [LinearEquiv.finrank_eq ((pairResidual x y X Y).quotKerEquivOfSurjective (pair_surjective _ _ _ _))]
 simp [EndVec,Module.finrank_prod,Module.finrank_pi]
lemma det_from_rank(x y:Points R)(h:Function.Surjective (orbitLin x y)):
 (orbitMatrix x y).det≠0:=by
 have E:Function.Surjective (fun v=>orbitMatrix x y*ᵥ v):=by
  simpa only [orbit_matrix_actual] using h
 exact ((orbitMatrix x y).isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp E)).ne_zero
theorem generic_five(X Y:M2 K):
 candidate xGeneric yGeneric X Y≠0 ∧
 (∀u:Params K×Params K,directionalContract (orbitAll xGeneric yGeneric X Y u)
     (candidate xGeneric yGeneric X Y)=0) ∧
 homogeneous 4 (candidate xGeneric yGeneric X Y)∧
 (∀z:K,phase (bonus5 z) (candidate xGeneric yGeneric X Y)=z^4 • candidate xGeneric yGeneric X Y):=by
 exact ⟨candidate_nonzero _ _ _ _,fun u=>true_lambda4_leading _ _ _ _
   (det_from_rank _ _ generic_rank_lambda) u,true_degree_four _ _ _ _,fun z=>actual_bonus_weight _ _ _ _ z⟩
#print axioms actual_pair_kernel
#print axioms actual_quotient_dim
#print axioms generic_five
end AdS5CFT4.SUSY.AnalyticWard.Five
