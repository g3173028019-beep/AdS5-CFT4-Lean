import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
/-! The actual orthogonal vector-tensor generators, not a
fitted differential eigenvalue. Generic finite rank formula
for their quadratic Casimir is specialized to SO(5) R symmetry
of the D1 displacement primary. The two vector indices
transform by orthogonal congruence, infinitesimally a commutator
with the real skew elementary generator. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DefectLine.SO5Tensor
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Mat(ι:Type*):=Matrix ι ι ℂ
def delta(i j:ι):ℂ:=if i=j then 1 else 0
def E(i j:ι):Mat ι:=fun a b=>delta a i*delta b j
def J(i j:ι):Mat ι:=E i j-E j i
def act(i j:ι)(X:Mat ι):Mat ι:=J i j*X-X*J i j
lemma E_left(i j:ι)(X:Mat ι)(a b:ι):(E i j*X) a b=delta a i*X j b:=by
 rw [Matrix.mul_apply]
 simp only [E,mul_assoc,←Finset.mul_sum]
 simp [delta,ite_mul,Finset.sum_ite_eq']
lemma E_right(i j:ι)(X:Mat ι)(a b:ι):(X*E i j) a b=X a i*delta b j:=by
 rw [Matrix.mul_apply]
 simp only [E,←mul_assoc,←Finset.sum_mul]
 simp [delta,mul_ite,Finset.sum_ite_eq']
lemma sandwich(i j k l:ι)(X:Mat ι)(a b:ι):(E i j*X*E k l) a b=delta a i*X j k*delta b l:=by
 rw [E_right,E_left]

lemma same_sum(X:Mat ι):∑i:ι,∑j:ι,E i j*X*E i j=Xᵀ:=by
 ext a b
 simp_rw [Matrix.sum_apply,sandwich]
 simp [delta,ite_mul,mul_ite,Finset.sum_ite_eq']
lemma cross_sum(X:Mat ι):∑i:ι,∑j:ι,E i j*X*E j i=X.trace • (1:Mat ι):=by
 ext a b
 simp_rw [Matrix.sum_apply,sandwich]
 by_cases h:a=b
 · subst b
   simp [delta,ite_mul,mul_ite,Finset.sum_ite_eq',Matrix.trace,Matrix.one_apply]
 · simp [delta,ite_mul,mul_ite,h,Matrix.one_apply]
lemma swapped_same(X:Mat ι):∑i:ι,∑j:ι,E j i*X*E j i=Xᵀ:=by
 rw [Finset.sum_comm,same_sum]
lemma swapped_cross(X:Mat ι):∑i:ι,∑j:ι,E j i*X*E i j=X.trace • (1:Mat ι):=by
 rw [Finset.sum_comm,cross_sum]

theorem J_sandwich(X:Mat ι):
 ∑i:ι,∑j:ι,J i j*X*J i j=(2:ℂ) • (Xᵀ-X.trace • (1:Mat ι)):=by
 have H(i j:ι):J i j*X*J i j=E i j*X*E i j+E j i*X*E j i-
     E i j*X*E j i-E j i*X*E i j:=by unfold J;noncomm_ring
 simp_rw [H,Finset.sum_sub_distrib,Finset.sum_add_distrib]
 rw [same_sum,swapped_same,cross_sum,swapped_cross]
 module

theorem J_square:
 ∑i:ι,∑j:ι,J i j*J i j=(-2*((Fintype.card ι:ℂ)-1)) • (1:Mat ι):=by
 have H:=J_sandwich (1:Mat ι)
 simp only [Matrix.mul_one,Matrix.transpose_one,Matrix.trace_one] at H
 rw [H]
 module

def casimir(X:Mat ι):Mat ι:=(-1/4:ℂ) • (∑i:ι,∑j:ι,act i j (act i j X))
theorem actual_casimir(X:Mat ι):
 casimir X=((Fintype.card ι:ℂ)-1) • X+Xᵀ-X.trace • (1:Mat ι):=by
 have H(i j:ι):act i j (act i j X)=J i j*J i j*X-(2:ℂ) • (J i j*X*J i j)+X*(J i j*J i j):=by
  unfold act
  rw [two_smul]
  noncomm_ring
 unfold casimir
 simp_rw [H,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.smul_sum,←Finset.sum_mul,←Finset.mul_sum]
 rw [J_square,J_sandwich]
 simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
 module

theorem defect_SO5_casimir(X:Mat (Fin 5)):
 casimir X=(4:ℂ) • X+Xᵀ-X.trace • (1:Mat (Fin 5)):=by
 rw [actual_casimir];norm_num

#print axioms J_sandwich
#print axioms actual_casimir
#print axioms defect_SO5_casimir
end AdS5CFT4.SUSY.DefectLine.SO5Tensor
