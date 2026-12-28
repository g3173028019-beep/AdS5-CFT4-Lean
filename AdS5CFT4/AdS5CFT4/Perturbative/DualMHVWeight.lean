import AdS5CFT4.Perturbative.DualOpenTheta
import Mathlib.LinearAlgebra.Determinant
/-! # Actual exterior δ⁸ inversion weight.
The unquotiented transformed total supermomentum is a genuine eight-
form list, with one 2×2 matrix acting on each R-flavor. Derive the
determinant factor in the actual exterior algebra rather than treating
the Grassmann delta as an ordinary scalar. The bosonic momentum delta's
distributional Jacobian remains distinct. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix Module Finset AdS5CFT4.SUSY
open scoped Matrix
/-- An actual alternating multilinear exterior product evaluated on
the rows of a coefficient matrix. No independence of the vectors is
required. This common mathematical identity applies to the true Ward
generators, including their possible degenerate cases. -/
theorem wedge_rows {V:Type*} [AddCommGroup V] [Module ℂ V] (m:ℕ)
    (v:Fin m→V) (M:Matrix (Fin m) (Fin m) ℂ):
    ExteriorAlgebra.ιMulti ℂ m (fun i=>∑ j,M i j•v j)=
      M.det•ExteriorAlgebra.ιMulti ℂ m v:=by
  let b:=Pi.basisFun ℂ (Fin m)
  let F: (Fin m→ℂ)→ₗ[ℂ]V:=b.constr ℂ v
  let A: (Fin m→ℂ) [⋀^Fin m]→ₗ[ℂ] ExteriorAlgebra ℂ V:=
    (ExteriorAlgebra.ιMulti ℂ m).compLinearMap F
  let G: (Fin m→ℂ) [⋀^Fin m]→ₗ[ℂ] ExteriorAlgebra ℂ V:=
    b.det.smulRight (ExteriorAlgebra.ιMulti ℂ m v)
  have R (i:Fin m):F (b i)=v i:=by simp [F]
  have E:A b=ExteriorAlgebra.ιMulti ℂ m v:=by
    change ExteriorAlgebra.ιMulti ℂ m (fun i=>F (b i))=_
    simp only [R]
  have C:G b=ExteriorAlgebra.ιMulti ℂ m v:=by
    change b.det b•ExteriorAlgebra.ιMulti ℂ m v=_
    rw [Basis.det_self,one_smul]
  have H:A=G:=by
    apply Basis.ext_alternating b
    intro i I
    let σ:Equiv.Perm (Fin m):=Equiv.ofBijective i (Finite.injective_iff_bijective.1 I)
    change A (b ∘ σ)=G (b ∘ σ)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm,E,C]
  have Frow (i:Fin m):F (M i)=∑ j,M i j•v j:=by simp [F,b]
  have D:b.det (fun i=>M i)=M.det:=by
    rw [Basis.det_apply,show b.toMatrix (fun i=>M i)=Mᵀ by ext i j;simp [b,Basis.toMatrix_apply],
        Matrix.det_transpose]
  have L:=DFunLike.congr_fun H (fun i=>M i)
  change ExteriorAlgebra.ιMulti ℂ m (fun i=>F (M i))=
    b.det (fun i=>M i)•ExteriorAlgebra.ιMulti ℂ m v at L
  simpa only [Frow,D] using L
def mixMatrix (X:Mat):Matrix (Fin 8) (Fin 8) ℂ:=
    fun i j=>if (Ward.order.symm i).1=(Ward.order.symm j).1 then
       X (Ward.order.symm i).2 (Ward.order.symm j).2 else 0
theorem mix_det (X:Mat):(mixMatrix X).det=X.det^4:=by
  let e:=Ward.order.symm.trans (Equiv.prodComm (Fin 4) (Fin 2))
  have E:mixMatrix X=(Matrix.blockDiagonal (fun _:Fin 4=>X)).submatrix e e:=by
    ext i j;rfl
  rw [E,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]
  simp
def mixedQ {n:ℕ} (X:Mat) (u:Fin n→Weyl) (i:Fin 8):Ward.LegVector n:=
    act X (fun β=>Ward.qVector u β (Ward.order.symm i).1) (Ward.order.symm i).2
theorem mix_read {n:ℕ} (X:Mat) (u:Fin n→Weyl) (i:Fin 8):
    mixedQ X u i=∑ j:Fin 8,mixMatrix X i j•Ward.qFactors u j:=by
  rw [←Equiv.sum_comp Ward.order (fun j:Fin 8=>mixMatrix X i j•Ward.qFactors u j)]
  unfold mixedQ act mixMatrix Ward.qFactors
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
  simp_rw [ite_smul,zero_smul]
  rw [sum_comm]
  simp
theorem actual_delta_weight {n:ℕ} (X:Mat) (u:Fin n→Weyl):
    ExteriorAlgebra.ιMulti ℂ 8 (mixedQ X u)=X.det^4•Ward.delta8 u:=by
  have E:mixedQ X u=(fun i=>∑ j:Fin 8,mixMatrix X i j•Ward.qFactors u j):=funext (mix_read X u)
  rw [E,wedge_rows,mix_det]
  rfl
def invertedQFactors {n:ℕ} (N:0<n) (u v:Fin n→Weyl) (base:Mat)
    (P:∀α d,Ward.totalP u v α d=0) (θ₀:Fin 2→Fin 4→Ward.LegVector n)
    (H:∀i≤n,((fromWard N u v base P).x i).det≠0) (i:Fin 8):Ward.LegVector n:=
    openQPrime N u v base P θ₀ H (Ward.order.symm i).2 (Ward.order.symm i).1
theorem actual_inverted_delta8 {n:ℕ} (N:0<n) (u v:Fin n→Weyl) (base:Mat)
    (P:∀α d,Ward.totalP u v α d=0) (θ₀:Fin 2→Fin 4→Ward.LegVector n)
    (H:∀i≤n,((fromWard N u v base P).x i).det≠0):
    ExteriorAlgebra.ιMulti ℂ 8 (invertedQFactors N u v base P θ₀ H)=
      (base.det⁻¹)^4•Ward.delta8 u:=by
  have E:invertedQFactors N u v base P θ₀ H=mixedQ base⁻¹ u:=by
    funext i;unfold invertedQFactors mixedQ
    exact total_prime_mismatch N u v base P θ₀ H _ _
  rw [E,actual_delta_weight,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.actual_inverted_delta8
