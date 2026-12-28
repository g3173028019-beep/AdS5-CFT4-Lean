import AdS5CFT4.Perturbative.QSCPhysicalExponentJet
import AdS5CFT4.Perturbative.QSCExponentCharacteristic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-! Actual finite-coupling physical Q_{a|i} charge readout
(Eq.2.12 of 1504.06640v3). The rank-one exponent matrix is
not an ansatz: it is the limit of the original QQ transport
with the stated two-term asymptotic. Distinct AdS exponents
and nonzero leading columns imply the actual leading matrix
is invertible, without an independent determinant condition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
set_option backward.isDefEq.respectTransparency false

theorem exponent_row_eigen_on_ray(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:RightRayQQ p r q)
    (m h A R:Vec4)(C D:Mat4)(B:SourceAsymptotics p r q m h A R C D)(a i:Fin 4):
    (h i-m a)*C a i=I*A a*(∑b:Fin 4,R b*C b i):=by
  have E:=actual_exponent_row_on_ray p r q H m h A R C D B a i
  calc
    _=(-I)*(I*(h i-m a)*C a i):=by
      ring_nf
      simp [I_sq]
      ring
    _=_:=by rw [E];ring

theorem actual_exponent_matrix_on_ray(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:RightRayQQ p r q)
    (m h A R:Vec4)(C D:Mat4)(B:SourceAsymptotics p r q m h A R C D):
    exponentMatrix m A R*C=C*diagonal h:=by
  ext a i
  unfold exponentMatrix
  rw [add_mul,Matrix.add_apply,diagonal_mul,mul_diagonal,vecMulVec_mul,vecMulVec_apply,vecMul_apply_eq_sum]
  have E:=exponent_row_eigen_on_ray p r q H m h A R C D B a i
  change m a*C a i+(I*A a)*(∑b:Fin 4,R b*C b i)=C a i*h i
  linear_combination -E

theorem leading_cols_eigen(m h A R:Vec4)(C:Mat4)
    (E:exponentMatrix m A R*C=C*diagonal h)(i:Fin 4):
    (exponentMatrix m A R).mulVecLin (C.col i)=h i • C.col i:=by
  ext a
  have Q:=congrArg (fun M:Mat4=>M a i) E
  rw [Matrix.mul_diagonal,Matrix.mul_apply] at Q
  simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.col_apply,
    Pi.smul_apply,smul_eq_mul,mul_comm] using Q

theorem leading_det_nonzero(m h A R:Vec4)(C:Mat4)
    (E:exponentMatrix m A R*C=C*diagonal h)
    (H:Function.Injective h)(N:∀i,C.col i≠0):
    det C≠0:=by
  let f:Module.End ℂ Vec4:=(exponentMatrix m A R).mulVecLin
  have V:∀i,f.HasEigenvector (h i) (C.col i):=by
    intro i
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
    exact ⟨leading_cols_eigen m h A R C E i,N i⟩
  have L:LinearIndependent ℂ C.col:=f.eigenvectors_linearIndependent' h H _ V
  have W:Matrix.Nonsingular C:=Matrix.Nonsingular.of_linearIndependent_col L
  exact Matrix.nonsingular_iff_det_ne_zero.mp W

theorem actual_physical_charge_on_ray(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:RightRayQQ p r q)
    (m h A R:Vec4)(C D:Mat4)(B:SourceAsymptotics p r q m h A R C D)
    (M:Function.Injective m)(J:Function.Injective h)(N:∀i,C.col i≠0)(a:Fin 4):
    A a*R a=I*(∏j:Fin 4,(m a-h j))/(∏j∈Finset.univ.erase a,(m a-m j)):=by
  have E:=actual_exponent_matrix_on_ray p r q H m h A R C D B
  exact real_source_residue m h A R C (leading_det_nonzero m h A R C E J N) M E a

theorem actual_exponent_matrix(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (m h A R:Vec4)(C D:Mat4)(B:SourceAsymptotics p r q m h A R C D):
    exponentMatrix m A R*C=C*diagonal h:=
  actual_exponent_matrix_on_ray p r q (.of_forall fun t=>H t) m h A R C D B

theorem actual_physical_charge(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (m h A R:Vec4)(C D:Mat4)(B:SourceAsymptotics p r q m h A R C D)
    (M:Function.Injective m)(J:Function.Injective h)(N:∀i,C.col i≠0)(a:Fin 4):
    A a*R a=I*(∏j:Fin 4,(m a-h j))/(∏j∈Finset.univ.erase a,(m a-m j)):=
  actual_physical_charge_on_ray p r q (.of_forall fun t=>H t) m h A R C D B M J N a

#print axioms actual_exponent_matrix
#print axioms actual_physical_charge_on_ray
#print axioms actual_physical_charge
end AdS5CFT4.Perturbative.QSC.MixedQ
