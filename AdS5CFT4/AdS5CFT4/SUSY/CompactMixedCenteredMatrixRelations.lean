import AdS5CFT4.SUSY.CompactMixedMatrixRelation
import AdS5CFT4.SUSY.CompactMixedCartanCenter
/-! The genuine SU trace-centered creation matrices satisfy the
same relation outputs [Z,Ψ] and Ψ² as the uncentered letters.
The odd center anticommutes, so its shift leaves Ψ² unchanged. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def relRawZ(N:ℕ):OpMat N:=fun i j=>BC (i,j)
def relRawF(N:ℕ):OpMat N:=fun i j=>FC (i,j)
def relDiagZ(N:ℕ):OpMat N:=Matrix.diagonal fun _=>(N:ℂ)⁻¹ • TB N
def relDiagF(N:ℕ):OpMat N:=Matrix.diagonal fun _=>(N:ℂ)⁻¹ • TF N
def relZ(N:ℕ):OpMat N:=relRawZ N-relDiagZ N
def relF(N:ℕ):OpMat N:=relRawF N-relDiagF N

lemma relZ_read(N:ℕ)(i j:Fin N):relZ N i j=cartBC i j:=by
  by_cases E:i=j <;>simp [relZ,relRawZ,relDiagZ,cartBC,Matrix.diagonal_apply,E]
lemma relF_read(N:ℕ)(i j:Fin N):relF N i j=cartFC i j:=by
  by_cases E:i=j <;>simp [relF,relRawF,relDiagF,cartFC,Matrix.diagonal_apply,E]
lemma relStable_TB(N:ℕ):relStable (TB N):=relStable_sum _ _ fun i _=>relStable_BC (i,i)
lemma relStable_TF(N:ℕ):relStable (TF N):=relStable_sum _ _ fun i _=>relStable_FC (i,i)
lemma relZ_stable(N:ℕ):matStable (relZ N):=by
  intro i j
  rw [relZ_read]
  unfold cartBC
  apply relStable_sub (relStable_BC _) _
  by_cases E:i=j
  · rw [if_pos E];exact relStable_smul (relStable_TB N) _
  · rw [if_neg E];exact relStable_zero
lemma relF_stable(N:ℕ):matStable (relF N):=by
  intro i j
  rw [relF_read]
  unfold cartFC
  apply relStable_sub (relStable_FC _) _
  by_cases E:i=j
  · rw [if_pos E];exact relStable_smul (relStable_TF N) _
  · rw [if_neg E];exact relStable_zero

lemma rawZ_diagF(N:ℕ):relRawZ N*relDiagF N=relDiagF N*relRawZ N:=by
  ext i j
  simp only [relRawZ,relDiagF,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_smul_comm,smul_mul_assoc]
  rw [comm_zero.mp (TF_BC (i,j))]
lemma diagZ_rawF(N:ℕ):relDiagZ N*relRawF N=relRawF N*relDiagZ N:=by
  ext i j
  simp only [relRawF,relDiagZ,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_smul_comm,smul_mul_assoc]
  rw [comm_zero.mp (TB_FC (i,j))]
lemma TB_TF_comm(N:ℕ):comm (TB N) (TF N)=0:=by
  unfold TF
  simp only [comm_sumR,TB_FC,Finset.sum_const_zero]
lemma diagZ_diagF(N:ℕ):relDiagZ N*relDiagF N=relDiagF N*relDiagZ N:=by
  unfold relDiagZ relDiagF
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [smul_mul_assoc,mul_smul_comm,comm_zero.mp (TB_TF_comm N)]
  rw [smul_mul_assoc,mul_smul_comm]

lemma TF_sq(N:ℕ):TF N*TF N=0:=by
  have E:anti (TF N) (TF N)=0:=by
    change anti (TF N) (∑i:Fin N,FC (i,i))=0
    simp only [anti_sumR,TF_FC_anti,Finset.sum_const_zero]
  apply LinearMap.ext;intro v
  have K:=LinearMap.congr_fun E v
  change TF N (TF N v)+TF N (TF N v)=0 at K
  change TF N (TF N v)=0
  have H:(2:ℂ) • TF N (TF N v)=0:=by rw [two_smul];exact K
  exact (smul_eq_zero.mp H).resolve_left (by norm_num)
lemma diagF_sq(N:ℕ):relDiagF N*relDiagF N=0:=by
  unfold relDiagF
  rw [Matrix.diagonal_mul_diagonal]
  simp only [smul_mul_assoc,mul_smul_comm,TF_sq,smul_zero,Matrix.diagonal_zero]
lemma rawF_diagF(N:ℕ):relRawF N*relDiagF N+relDiagF N*relRawF N=0:=by
  ext i j
  simp only [relRawF,relDiagF,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_smul_comm,
    smul_mul_assoc,←smul_add,Matrix.zero_apply]
  have E:=TF_FC_anti (i,j)
  change TF N*FC (i,j)+FC (i,j)*TF N=0 at E
  rw [add_comm,E,smul_zero]

lemma commutator_shift_generic{R:Type*}[Ring R](A B C D:R)
    (h1:A*D=D*A)(h2:C*B=B*C)(h3:C*D=D*C):
    (A-C)*(B-D)-(B-D)*(A-C)=A*B-B*A:=by
  simp only [sub_mul,mul_sub,h1,h2,h3]
  abel

lemma odd_square_shift_generic{R:Type*}[Ring R](A D:R)
    (h1:A*D+D*A=0)(h2:D*D=0):(A-D)^2=A^2:=by
  rw [pow_two,pow_two]
  calc
    _=A*A-(A*D+D*A)+D*D:=by rw [sub_mul,mul_sub,mul_sub];abel
    _=_:=by rw [h1,h2,sub_zero,add_zero]

lemma actual_centered_commutator(N:ℕ):
    relZ N*relF N-relF N*relZ N=relRawZ N*relRawF N-relRawF N*relRawZ N:=by
  unfold relZ relF
  exact commutator_shift_generic (relRawZ N) (relRawF N) (relDiagZ N) (relDiagF N) (rawZ_diagF N) (diagZ_rawF N) (diagZ_diagF N)

lemma actual_centered_odd_square(N:ℕ):relF N^2=relRawF N^2:=by
  unfold relF
  exact odd_square_shift_generic (relRawF N) (relDiagF N) (rawF_diagF N) (diagF_sq N)

theorem actual_centered_mixed_relation(N:ℕ):matEqRel (relF N*relZ N) (relZ N*relF N):=by
  apply matEqRel_symm
  intro i j v
  change ((relZ N*relF N-relF N*relZ N) i j) v∈relationSpan N
  rw [actual_centered_commutator]
  have E:(relRawZ N*relRawF N-relRawF N*relRawZ N) i j=Bplus i j:=by
    apply LinearMap.ext;intro w
    simp only [Matrix.sub_apply,Matrix.mul_apply,LinearMap.sub_apply,LinearMap.sum_apply,
      Module.End.mul_apply,Bplus,Finset.sum_sub_distrib,relRawZ,relRawF]
  rw [E];exact Bplus_relation _ _ _
theorem actual_centered_odd_relation(N:ℕ):matEqRel (relF N^2) 0:=by
  intro i j v
  rw [actual_centered_odd_square]
  simp only [Matrix.zero_apply,LinearMap.sub_apply,LinearMap.zero_apply,sub_zero,pow_two,
    Matrix.mul_apply,relRawF,LinearMap.sum_apply,Module.End.mul_apply]
  have H:=Fplus_relation i j v
  simpa only [Fplus,LinearMap.sum_apply,Module.End.mul_apply] using H

#print axioms actual_centered_commutator
#print axioms actual_centered_odd_square
#print axioms actual_centered_mixed_relation
#print axioms actual_centered_odd_relation
end AdS5CFT4.SUSY.CompactMixed
