import AdS5CFT4.Protected.AdjointGaussian
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Trace of the actual matrix Jordan multiplication. These are the
literal endomorphisms on N² matrix coordinates. Traceless projection
must still be inserted between these factors before the SU(N) color
triangle is obtained; U(N) is not substituted for SU(N). -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
open scoped Kronecker
abbrev M(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev E(N:ℕ):=Matrix (Fin N×Fin N) (Fin N×Fin N) ℂ

def flat{N:ℕ}(A:M N):(Fin N×Fin N)→ℂ:=fun i=>A i.1 i.2

def left{N:ℕ}(A:M N):E N:=A ⊗ₖ (1:M N)
def right{N:ℕ}(A:M N):E N:=(1:M N) ⊗ₖ Aᵀ

def Jordan{N:ℕ}(A:M N):E N:=(1/2:ℂ)•(left A+right A)
def jprod{N:ℕ}(A B:M N):M N:=(1/2:ℂ)•(A*B+B*A)
def cubic{N:ℕ}(A B C:M N):ℂ:=trace (jprod A B*C)

lemma left_vec{N:ℕ}(A B:M N):left A*ᵥ flat B=flat (A*B):=by
 funext i;rcases i with ⟨i,j⟩
 simp [left,flat,mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,Matrix.mul_apply,Matrix.one_apply]

lemma right_vec{N:ℕ}(A B:M N):right A*ᵥ flat B=flat (B*A):=by
 funext i;rcases i with ⟨i,j⟩
 simp [right,flat,mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,Matrix.mul_apply,Matrix.one_apply,mul_comm]

lemma actual_jordan{N:ℕ}(A B:M N):Jordan A*ᵥ flat B=flat (jprod A B):=by
 rw [Jordan,smul_mulVec,add_mulVec,left_vec,right_vec] <;> rfl

lemma actual_jordan_id{N:ℕ}(A:M N):Jordan A*ᵥ flat (1:M N)=flat A:=by
 rw [actual_jordan,jprod,mul_one,one_mul,←two_smul ℂ A,smul_smul]
 simp

lemma cyclic_cubic{N:ℕ}(A B C:M N):cubic A B C=cubic B C A:=by
 simp only [cubic,jprod,smul_mul,add_mul,trace_smul,trace_add]
 rw [trace_mul_cycle B C A,trace_mul_cycle C B A,trace_mul_cycle A C B]

lemma symmetric_cubic{N:ℕ}(A B C:M N):cubic A B C=cubic B A C:=by
 rw [cubic,cubic,jprod,jprod,add_comm (A*B)]

lemma jordan_trace_two{N:ℕ}(A B:M N)(hA:trace A=0)(hB:trace B=0):
 trace (Jordan A*Jordan B)=(N:ℂ)/2*trace (A*B):=by
 simp only [Jordan,left,right,Matrix.smul_mul,Matrix.mul_smul,smul_smul,add_mul,mul_add,trace_smul,trace_add,
   ←mul_kronecker_mul,one_mul,mul_one,trace_kronecker,←transpose_mul,trace_transpose,trace_one,Fintype.card_fin,hA,hB,smul_eq_mul]
 rw [trace_mul_comm B A]
 ring

/-- The raw full-matrix trace has a separate U(1) contribution. -/
theorem jordan_trace_three{N:ℕ}(A B C:M N)(hA:trace A=0)(hB:trace B=0)(hC:trace C=0):
 trace (Jordan A*Jordan B*Jordan C)=(N:ℂ)/4*cubic A B C:=by
 simp only [Jordan,left,right,Matrix.smul_mul,Matrix.mul_smul,smul_smul,add_mul,mul_add,trace_smul,trace_add,
   ←mul_kronecker_mul,one_mul,mul_one,trace_kronecker,←transpose_mul,trace_transpose,trace_one,Fintype.card_fin,hA,hB,hC,
   cubic,jprod,smul_eq_mul]
 rw [trace_mul_comm C (B*A)]
 ring

#print axioms actual_jordan
#print axioms jordan_trace_two
#print axioms jordan_trace_three
end AdS5CFT4.Protected.CubicColor
