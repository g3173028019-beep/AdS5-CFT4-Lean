import AdS5CFT4.Moduli.TenS5SL3SignedBasis
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
def atHalf(P Q:Mat3)(i:Axis):Mat3:=if i<3 then P else Q
def blockMat(c:ℝ)(P Q:Mat3):BMat
 | .inl a,.inl b=>if a=b then c else 0
 | .inr (i,p),.inr (j,q)=>if i=j then atHalf P Q i p q else 0
 | _,_=>0
lemma actual_half_mul(P Q R S:Mat3)(i:Axis):atHalf P Q i*atHalf R S i=atHalf (P*R) (Q*S) i:=by unfold atHalf;split_ifs <;>rfl
/-- Literal nine singleton and six 3×3 axial blocks; all off-axis
matrix products absent by the true Kronecker support. -/
theorem actual_block_mul(c d:ℝ)(P Q R S:Mat3):blockMat c P Q*blockMat d R S=blockMat (c*d) (P*R) (Q*S):=by
 ext n m;rw [Matrix.mul_apply,Fintype.sum_sum_type]
 cases n with
 | inl a=>cases m with
   | inl b=>
     simp only [blockMat,zero_mul,Finset.sum_const_zero,add_zero]
     rw [sum_eq_single a]
     · simp
     · intro x _ hx;simp [Ne.symm hx]
     · simp
   | inr b=>simp [blockMat]
 | inr u=>cases m with
   | inl b=>simp [blockMat]
   | inr v=>
     rcases u with ⟨i,p⟩;rcases v with ⟨j,q⟩
     simp only [blockMat,zero_mul,Finset.sum_const_zero,zero_add]
     rw [Fintype.sum_prod_type,sum_eq_single i]
     · by_cases h:i=j
       · subst j;simp only [if_pos rfl,Finset.sum_mul]
         rw [←actual_half_mul P Q R S i];rfl
       · simp [h]
     · intro x _ hx;simp [Ne.symm hx]
     · simp
lemma actual_block_one:blockMat 1 (1:Mat3) 1=1:=by
 ext n m;cases n <;>cases m
 all_goals try simp [blockMat,Matrix.one_apply]
 rename_i u v;rcases u with ⟨i,p⟩;rcases v with ⟨j,q⟩;by_cases h:i=j
 · subst j;simp [blockMat,atHalf,Matrix.one_apply]
 · simp [blockMat,Matrix.one_apply,h]
/-- Actual 27 trace weight 9+3·3+3·3, not guessed normalization. -/
theorem actual_block_trace(c:ℝ)(P Q:Mat3):(blockMat c P Q).trace=9*c+3*P.trace+3*Q.trace:=by
 change (∑n:BIdx,blockMat c P Q n n)=_
 rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
 simp only [blockMat,if_true]
 unfold atHalf Matrix.trace Matrix.diag
 rw [Fintype.sum_prod_type]
 norm_num [Fin.sum_univ_succ];ring
def sectorUpper(P Q:Mat3):M27:=signedPush (blockMat 1 P Q)
def sectorLower(P Q:Mat3):M27:=signedPush (blockMat 1 Q P)
lemma actual_pull_upper(P Q:Mat3):signedPull (sectorUpper P Q)=blockMat 1 P Q:=actual_pull_push _
lemma actual_pull_lower(P Q:Mat3):signedPull (sectorLower P Q)=blockMat 1 Q P:=actual_pull_push _
/-- Original 27 inverse pair, given actual symmetric SL3 inverse Q. -/
theorem actual_sector_inverse(P Q:Mat3)(hPQ:P*Q=1)(hQP:Q*P=1):sectorUpper P Q*sectorLower P Q=1∧sectorLower P Q*sectorUpper P Q=1:=by
 constructor <;>apply actual_signedPull_injective
 all_goals rw [actual_pull_mul,actual_pull_upper,actual_pull_lower,actual_block_mul,hPQ,hQP,one_mul,actual_block_one,actual_pull_one]
#print axioms actual_block_mul
#print axioms actual_block_trace
#print axioms actual_sector_inverse
end AdS5CFT4.Moduli.ChiralSL3
