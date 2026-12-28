import AdS5CFT4.SUSY.TensorTorusWeylEquation
import AdS5CFT4.SUSY.TensorTorusCentralKK
/-! The actual complex solution subspace of the chiral
Weyl momentum equation for a nonzero torus integer mode,
not a determinant-based count. Its canonical lower
two-component Weyl member is free; the other is fixed
by the measured Schur complement. Majorana reality of
Fourier fields pairs conjugate momenta, not an
additional halving of a single complex Fourier mode. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.TensorSpin
open AdS5CFT4.Localization.TensorTorus

def weylOp(p:Momentum6):W4→ₗ[ℂ]W4 where
 toFun w:=z6 p *ᵥ w
 map_add':=by intro a b;exact Matrix.mulVec_add _ _ _
 map_smul':=by intro c a;exact Matrix.mulVec_smul _ _ _
def weylKernel(p:Momentum6):Submodule ℂ W4:=(weylOp p).ker
def weylEquiv(p:Momentum6)(H:eta p≠0)(N:sq6 p=0):W2≃ₗ[ℂ]weylKernel p where
 toFun V:=⟨joinW (transfer p V) V,(actual_nonzero_KK_solution p H N (transfer p V) V).2 rfl⟩
 invFun w:=lowerW w.val
 left_inv V:=read_lower _ _
 right_inv:=by
  intro w;apply Subtype.ext
  have E:z6 p *ᵥ w.val=0:=w.property
  rw [←join_read w.val] at E
  have F:upperW w.val=transfer p (lowerW w.val):=
   (actual_nonzero_KK_solution p H N _ _).1 E
  change joinW (transfer p (lowerW w.val)) (lowerW w.val)=w.val
  rw [←F,join_read]
 map_add':=by
  intro U V;apply Subtype.ext
  change joinW (transfer p (U+V)) (U+V)=joinW (transfer p U) U+joinW (transfer p V) V
  funext i
  fin_cases i <;>simp [joinW,transfer,Matrix.mulVec_add,smul_add] <;>ring
 map_smul':=by
  intro c U;apply Subtype.ext
  change joinW (transfer p (c•U)) (c•U)=c•joinW (transfer p U) U
  funext i;fin_cases i <;>simp [joinW,transfer,Matrix.mulVec_smul,smul_comm c] <;>ring
theorem actual_weyl_dimension(p:Momentum6)(H:eta p≠0)(N:sq6 p=0):
 Module.finrank ℂ (weylKernel p)=2:=by
 rw [←LinearEquiv.finrank_eq (weylEquiv p H N),Module.finrank_pi_fintype]
 simp
theorem actual_kk_weyl_dimension(p:FourMomentum)(x y A:ℝ)(Y:0<y)(H:0<A)(q:Cycle)(hq:q≠(0,0))
 (N:sq6 (kkMomentum p x y A q)=0):
 Module.finrank ℂ (weylKernel (kkMomentum p x y A q))=2:=by
 apply actual_weyl_dimension _ _ N
 intro E
 have B:=actual_nonzero_quantized_central p x y A Y H q hq
 rw [E,map_zero] at B
 have P:0<(2*Real.pi)^2*min 1 (y^2)/(A*y):=by positivity
 exact (not_le_of_gt P) B
#print axioms actual_weyl_dimension
#print axioms actual_kk_weyl_dimension
end AdS5CFT4.SUSY.TensorSpin
