import AdS5CFT4.Perturbative.QSCMixedDetVerticalOrbit
import AdS5CFT4.Perturbative.QSCOmegaPhysicalPair
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The actual Q mixed matrix has a regular inverse at every
point on a regular vertical orbit approaching a common
nonzero leading eigenbasis. This discharges the pointwise
nonzero determinant premise of physical Q reconstruction.
Distinct asymptotic exponents, a common leading basis on
both rays, and physical QQ on the regular orbit are inputs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
open AdS5CFT4.Perturbative.QSC.Omega (hatCharges)
set_option backward.isDefEq.respectTransparency false

theorem physical_basis_nonsingular(p r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ)(H:verticalQQ p r q u)
    (j1 j2 j3 d s1 s2:ℂ)(A R:Vec4)(C D:Mat4)
    (B:SourceAsymptotics p r q (tildeCharges j1 j2 j3) (hatCharges d s1 s2) A R C D)
    (HR:RightRayQQ p r q)
    (L:VerticalLeading q (tildeCharges j1 j2 j3) (hatCharges d s1 s2) u C)
    (J:Function.Injective (hatCharges d s1 s2))(N:∀i,C.col i≠0):
    det (upper q u)≠0:=by
  have E:=actual_exponent_matrix_on_ray p r q HR _ _ A R C D B
  exact actual_vertical_inverse_nonsingular p r q u H _ _
    (by rw [tilde_charge_sum,hat_charge_sum]) C L (leading_det_nonzero _ _ A R C E J N)

theorem physical_projection_from_basis(p r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ)(H:verticalQQ p r q u)
    (j1 j2 j3 d s1 s2:ℂ)(A R:Vec4)(C D:Mat4)
    (B:SourceAsymptotics p r q (tildeCharges j1 j2 j3) (hatCharges d s1 s2) A R C D)
    (HR:RightRayQQ p r q)
    (L:VerticalLeading q (tildeCharges j1 j2 j3) (hatCharges d s1 s2) u C)
    (J:Function.Injective (hatCharges d s1 s2))(N:∀i,C.col i≠0):
    downQ (r u) (upper q u)⬝ᵥupQ (p u) (upper q u)=0:=by
  have V:=physical_basis_nonsingular p r q u H j1 j2 j3 d s1 s2 A R C D B HR L J N
  have T:r u⬝ᵥp u=0:=by simpa [rising] using (H 0).2
  rw [actual_Q_pairing _ _ _ V,T]

theorem differentiable_det_four(q:ℂ→Mat4)(u:ℂ)
    (H:∀a b,DifferentiableAt ℂ (fun z=>q z a b) u):
    DifferentiableAt ℂ (fun z=>det (q z)) u:=by
  simp only [det_apply',Fin.prod_univ_four]
  change DifferentiableAt ℂ (∑s:Equiv.Perm (Fin 4),fun z=> (↑↑(Equiv.Perm.sign s):ℂ)*(q z (s 0) 0*q z (s 1) 1*q z (s 2) 2*q z (s 3) 3)) u
  apply DifferentiableAt.sum
  intro s _
  exact ((((H (s 0) 0).mul (H (s 1) 1)).mul (H (s 2) 2)).mul (H (s 3) 3)).const_mul _

theorem differentiable_inverse_four(q:ℂ→Mat4)(u:ℂ)
    (H:∀a b,DifferentiableAt ℂ (fun z=>q z a b) u)(N:det (q u)≠0)(a b:Fin 4):
    DifferentiableAt ℂ (fun z=>(q z)⁻¹ a b) u:=by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  apply (differentiable_det_four q u H).inv N |>.mul
  apply differentiable_det_four
  intro i j
  simp only [updateRow_apply]
  by_cases E:i=b
  · simp [E]
  · simpa [E] using H i j

#print axioms physical_basis_nonsingular
#print axioms physical_projection_from_basis
#print axioms differentiable_inverse_four
end AdS5CFT4.Perturbative.QSC.MixedQ
