import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Actual two-fundamental tensor representation and exchange projectors.
The trace of the projector times a color word is the measured trace on
the indicated symmetric/exterior subspace. -/
noncomputable section
open Matrix Finset
open scoped Kronecker
namespace AdS5CFT4.Localization.TwoTensorRep
abbrev M(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev K(N:ℕ):=Matrix (Fin N×Fin N) (Fin N×Fin N) ℂ
def swap(N:ℕ):K N:=fun i j↦if i=j.swap then 1 else 0
theorem swap_mul {N:ℕ}(X:K N)(i j:Fin N×Fin N):
    (swap N*X) i j=X i.swap j:=by
  rw [Matrix.mul_apply]
  rw [sum_eq_single i.swap]
  · simp [swap]
  · intro k _ H
    have E:i≠k.swap:=by intro E;apply H;simpa using (congrArg Prod.swap E).symm
    simp [swap,E]
  · simp
theorem mul_swap {N:ℕ}(X:K N)(i j:Fin N×Fin N):
    (X*swap N) i j=X i j.swap:=by
  rw [Matrix.mul_apply]
  rw [sum_eq_single j.swap]
  · simp [swap]
  · intro k _ H;simp [swap,H]
  · simp
theorem swap_square (N:ℕ):swap N*swap N=1:=by
  ext i j
  rw [swap_mul]
  simp [swap,Matrix.one_apply,Prod.swap_inj]
theorem swap_trace (N:ℕ):(swap N).trace=N:=by
  unfold Matrix.trace swap
  simp [Matrix.diag,Fintype.sum_prod_type,Prod.ext_iff,ite_and]
theorem swap_kronecker {N:ℕ}(A B:M N):
    (swap N)*(A⊗ₖ B)=(B⊗ₖ A)*(swap N):=by
  ext i j
  rw [swap_mul,mul_swap]
  simp [Matrix.kronecker_apply,mul_comm]
theorem swap_trace_kronecker {N:ℕ}(A B:M N):
    ((swap N)*(A⊗ₖ B)).trace=(A*B).trace:=by
  change (∑i:Fin N×Fin N,((swap N)*(A⊗ₖ B)) i i)=_
  simp_rw [swap_mul]
  rw [Fintype.sum_prod_type]
  change (∑i:Fin N,∑j:Fin N,A j i*B i j)=_
  rw [sum_comm]
  rfl
def proj {N:ℕ}(e:ℂ):K N:= (1/2:ℂ) • ((1:K N)+e • swap N)
def gen {N:ℕ}(A:M N):K N:=A⊗ₖ (1:M N)+(1:M N)⊗ₖ A
theorem proj_idempotent {N:ℕ}{e:ℂ}(h:e^2=1):
    proj (N:=N) e*proj e=proj e:=by
  unfold proj
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,swap_square,smul_add,smul_smul]
  have H:(1/2:ℂ)*e*((1/2)*e)=1/4:=by
    calc _=e^2/4:=by ring
         _=_:=by rw [h]
  rw [H]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring
theorem gen_comm {N:ℕ}(A:M N)(e:ℂ):
    proj e*gen A=gen A*proj e:=by
  unfold proj gen
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,swap_kronecker,smul_add]
  abel
theorem proj_trace {N:ℕ}(e:ℂ):(proj (N:=N) e).trace=((N:ℂ)^2+e*N)/2:=by
  simp [proj,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,Fintype.card_prod,Fintype.card_fin,swap_trace,smul_eq_mul]
  ring
theorem actual_projected_trace {N:ℕ}(e:ℂ)(X:K N):
    (proj e*X).trace=(X.trace+e*(swap N*X).trace)/2:=by
  simp [proj,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_add,smul_eq_mul]
  ring
#print axioms proj_idempotent
#print axioms gen_comm
#print axioms actual_projected_trace
end AdS5CFT4.Localization.TwoTensorRep
