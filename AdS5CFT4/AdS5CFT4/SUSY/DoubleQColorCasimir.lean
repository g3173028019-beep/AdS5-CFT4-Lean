import AdS5CFT4.SUSY.DoubleQColorCohomology
import Mathlib.RingTheory.MatrixAlgebra
/-! The actual inverse trace pairing on two finite matrix factors.
Independent entry contraction proves its conjugation invariance:
g_ai (g⁻¹)_jb g_cj (g⁻¹)_id summed over i,j is δ_ad δ_cb.
This tensor is then projected onto the traceless adjoint on both legs. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix Finset
open scoped TensorProduct Kronecker
set_option backward.isDefEq.respectTransparency false
abbrev FullColorPair(N:ℕ):=ColorMat N ⊗[ℂ] ColorMat N
def matrixUnit{N:ℕ}(i j:Fin N):ColorMat N:=Matrix.single i j 1
def fullCasimir(N:ℕ):FullColorPair N:=
 ∑i:Fin N,∑j:Fin N,matrixUnit i j ⊗ₜ[ℂ] matrixUnit j i
def matrixPairRead(N:ℕ):FullColorPair N ≃ₗ[ℂ] Matrix (Fin N×Fin N) (Fin N×Fin N) ℂ:=
 kroneckerLinearEquiv _ _ _ _ ℂ
theorem pair_entry{N:ℕ}(X Y:ColorMat N)(a b c d:Fin N):
 matrixPairRead N (X ⊗ₜ[ℂ] Y) (a,c) (b,d)=X a b*Y c d:=by
 rw [matrixPairRead,kroneckerLinearEquiv_tmul]
 rfl
lemma unit_entry{N:ℕ}(i j a b:Fin N):matrixUnit i j a b=if a=i∧b=j then 1 else 0:=by
 simp [matrixUnit,Matrix.single,eq_comm]
theorem fullCasimir_read{N:ℕ}(a b c d:Fin N):
 matrixPairRead N (fullCasimir N) (a,c) (b,d)=(if a=d then 1 else 0)*(if c=b then 1 else 0):=by
 simp only [fullCasimir,map_sum,Matrix.sum_apply,pair_entry,unit_entry]
 rw [Finset.sum_eq_single a]
 · rw [Finset.sum_eq_single b]
   · by_cases A:a=d <;>by_cases C:c=b <;>simp [A,C,eq_comm]
   · intro j _ h
     simp [show b≠j from Ne.symm h]
   · simp
 · intro i _ h
   apply Finset.sum_eq_zero;intro j _
   simp [show a≠i from Ne.symm h]
 · simp
lemma unit_mul{N:ℕ}(g:ColorMat N)(i j a b:Fin N):
 (g*matrixUnit i j) a b=if b=j then g a i else 0:=by
 by_cases H:b=j
 · subst b;simp [matrixUnit]
 · simp [matrixUnit,H,Matrix.mul_single_apply_of_ne _ _ _ _ _ H]
theorem conj_unit_read{N:ℕ}(g:Units (ColorMat N))(i j a b:Fin N):
 conjMat g (matrixUnit i j) a b=(g:ColorMat N) a i*((g⁻¹:Units (ColorMat N)):ColorMat N) j b:=by
 change (((g:ColorMat N)*matrixUnit i j)*((g⁻¹:Units (ColorMat N)):ColorMat N)) a b=_
 rw [Matrix.mul_apply]
 simp [unit_mul,ite_mul]
theorem fullCasimir_conj{N:ℕ}(g:Units (ColorMat N)):
 TensorProduct.map (conjMat g) (conjMat g) (fullCasimir N)=fullCasimir N:=by
 apply (matrixPairRead N).injective
 ext ⟨a,c⟩ ⟨b,d⟩
 rw [fullCasimir_read]
 simp only [fullCasimir,map_sum,TensorProduct.map_tmul,Matrix.sum_apply,pair_entry,conj_unit_read]
 let G:ColorMat N:=g
 let H:ColorMat N:=(g⁻¹:Units (ColorMat N))
 change (∑i:Fin N,∑j:Fin N,(G a i*H j b)*(G c j*H i d))=_
 calc _=(∑i:Fin N,G a i*H i d)*(∑j:Fin N,G c j*H j b):=by
       rw [Finset.sum_mul]
       apply Finset.sum_congr rfl;intro i _
       rw [Finset.mul_sum]
       apply Finset.sum_congr rfl;intro j _
       ring
      _=(G*H) a d*(G*H) c b:=by rw [Matrix.mul_apply,Matrix.mul_apply]
      _=_:=by
        have E:G*H=1:=by simp [G,H]
        rw [E]
        simp [Matrix.one_apply]
theorem fullCasimir_swap(N:ℕ):
 (TensorProduct.comm ℂ (ColorMat N) (ColorMat N)) (fullCasimir N)=fullCasimir N:=by
 simp only [fullCasimir,map_sum,TensorProduct.comm_tmul]
 rw [Finset.sum_comm]
#print axioms fullCasimir_read
#print axioms conj_unit_read
#print axioms fullCasimir_conj
#print axioms fullCasimir_swap
end AdS5CFT4.SUSY.Singleton.IndexDifferential
