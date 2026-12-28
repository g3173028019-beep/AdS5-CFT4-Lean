import Mathlib

/-! The literal Yang–Mills cubic vertex in D-component
Euclidean Feynman gauge. Physical momenta may have only four
nonzero components but the polarization sum retains all D=10.
No D=4 polarization substitution is permitted in the reduced
supersymmetric action. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open Finset
abbrev Vec(D:ℕ):=Fin D→ℂ

def metric {D:ℕ}(i j:Fin D):ℂ:=if i=j then 1 else 0
def dotV {D:ℕ}(P Q:Vec D):ℂ:=∑i,P i*Q i
def sqV {D:ℕ}(P:Vec D):ℂ:=dotV P P

def uSlot {D:ℕ}(P:Vec D)(i j k:Fin D):ℂ:=metric i j*P k
def vSlot {D:ℕ}(P:Vec D)(i j k:Fin D):ℂ:=metric j k*P i
def wSlot {D:ℕ}(P:Vec D)(i j k:Fin D):ℂ:=metric k i*P j
def tripleDot {D:ℕ}(A B:Fin D→Fin D→Fin D→ℂ):ℂ:=
  ∑i,∑j,∑k,A i j k*B i j k

theorem metric_sum {D:ℕ}(i:Fin D):∑j:Fin D,metric i j=1:=by
  simp [metric,Finset.sum_ite_eq']

theorem triple_diag {D:ℕ}(A B:Vec D):
    tripleDot (uSlot A) (uSlot B)=(D:ℂ)*dotV A B ∧
    tripleDot (vSlot A) (vSlot B)=(D:ℂ)*dotV A B ∧
    tripleDot (wSlot A) (wSlot B)=(D:ℂ)*dotV A B:=by
  have E(i j:Fin D)(a b:ℂ):metric i j*a*(metric i j*b)=metric i j*(a*b):=by
    by_cases H:i=j <;>simp [metric,H]
  unfold tripleDot uSlot vSlot wSlot
  simp_rw [E]
  refine ⟨?_,?_,?_⟩
  · simp_rw [←Finset.mul_sum]
    simp only [dotV,←Finset.sum_mul,metric_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · have H(i j:Fin D):∑k:Fin D,metric j k*(A i*B i)=A i*B i:=by rw [←Finset.sum_mul,metric_sum,one_mul]
    simp_rw [H]
    simp [dotV,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · have H(i j:Fin D):∑k:Fin D,metric k i*(A j*B j)=A j*B j:=by simp [metric,mul_ite,ite_mul]
    simp_rw [H]
    simp [dotV,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem triple_cross {D:ℕ}(A B:Vec D):
    tripleDot (uSlot A) (vSlot B)=dotV A B ∧
    tripleDot (vSlot A) (wSlot B)=dotV A B ∧
    tripleDot (wSlot A) (uSlot B)=dotV A B:=by
  unfold tripleDot uSlot vSlot wSlot dotV
  refine ⟨?_,?_,?_⟩
  · have E(i j k:Fin D):metric i j*A k*(metric j k*B i)=
        if i=j then if j=k then A k*B i else 0 else 0:=by
      by_cases H:i=j <;>by_cases J:j=k <;>simp [metric,H,J]
    simp_rw [E]
    simp [Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq']
  · have E(i j k:Fin D):metric j k*A i*(metric k i*B j)=
        if j=k then if k=i then A i*B j else 0 else 0:=by
      by_cases H:j=k <;>by_cases J:k=i <;>simp [metric,H,J]
    simp_rw [E]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
  · have E(i j k:Fin D):metric k i*A j*(metric i j*B k)=
        if i=k then if i=j then A j*B k else 0 else 0:=by
      by_cases H:i=k <;>by_cases J:i=j <;>simp [metric,H,J,eq_comm]
    simp_rw [E]
    simp [Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.sum_ite_eq']

def cubicVertex {D:ℕ}(P Q R:Vec D):Fin D→Fin D→Fin D→ℂ:=
  fun i j k=>uSlot (P-Q) i j k+vSlot (Q-R) i j k+wSlot (R-P) i j k

theorem triple_add_left {D:ℕ}(A B C:Fin D→Fin D→Fin D→ℂ):
    tripleDot (A+B) C=tripleDot A C+tripleDot B C:=by
  simp [tripleDot,add_mul,Finset.sum_add_distrib]

theorem triple_add_right {D:ℕ}(A B C:Fin D→Fin D→Fin D→ℂ):
    tripleDot A (B+C)=tripleDot A B+tripleDot A C:=by
  simp [tripleDot,mul_add,Finset.sum_add_distrib]

theorem triple_comm {D:ℕ}(A B:Fin D→Fin D→Fin D→ℂ):
    tripleDot A B=tripleDot B A:=by
  unfold tripleDot
  simp only [mul_comm]

theorem actual_cubic_square {D:ℕ}(P Q R:Vec D):
    tripleDot (cubicVertex P Q R) (cubicVertex P Q R)=
      ((D:ℂ)-1)*(sqV (P-Q)+sqV (Q-R)+sqV (R-P)):=by
  let A:=P-Q
  let B:=Q-R
  let C:=R-P
  have H:tripleDot (cubicVertex P Q R) (cubicVertex P Q R)=
      tripleDot (uSlot A) (uSlot A)+tripleDot (vSlot B) (vSlot B)+tripleDot (wSlot C) (wSlot C)+
        2*tripleDot (uSlot A) (vSlot B)+2*tripleDot (vSlot B) (wSlot C)+2*tripleDot (wSlot C) (uSlot A):=by
    change tripleDot (uSlot A+vSlot B+wSlot C) (uSlot A+vSlot B+wSlot C)=_
    simp only [triple_add_left,triple_add_right]
    rw [triple_comm (vSlot B) (uSlot A),triple_comm (wSlot C) (vSlot B),triple_comm (uSlot A) (wSlot C)]
    ring
  rw [H,(triple_diag A A).1,(triple_diag B B).2.1,(triple_diag C C).2.2,
    (triple_cross A B).1,(triple_cross B C).2.1,(triple_cross C A).2.2]
  have S(i:Fin D): A i+B i+C i=0:=by unfold A B C;simp only [Pi.sub_apply];ring
  have E(i:Fin D):2*(A i*B i+B i*C i+C i*A i)=
      -(A i*A i+B i*B i+C i*C i):=by
    linear_combination (A i+B i+C i)*S i
  have T:=congrArg (fun x:Fin D→ℂ=>∑i,x i) (funext E)
  simp only [Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_neg_distrib] at T
  unfold sqV dotV
  dsimp only [A,B,C] at T
  dsimp only [A,B,C]
  simp only [←Finset.mul_sum] at T
  simp only [Finset.sum_add_distrib] at T
  linear_combination T

theorem conserved_cubic {D:ℕ}(P Q R:Vec D)(H:∀i,P i+Q i+R i=0):
    tripleDot (cubicVertex P Q R) (cubicVertex P Q R)=
      3*((D:ℂ)-1)*(sqV P+sqV Q+sqV R):=by
  rw [actual_cubic_square]
  have E(i:Fin D):((P-Q) i)^2+((Q-R) i)^2+((R-P) i)^2=
      3*(P i^2+Q i^2+R i^2):=by
    simp only [Pi.sub_apply]
    linear_combination -(P i+Q i+R i)*H i
  have T:=congrArg (fun x:Fin D→ℂ=>∑i,x i) (funext E)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,pow_two] at T
  unfold sqV dotV
  linear_combination ((D:ℂ)-1)*T

#print axioms actual_cubic_square
#print axioms conserved_cubic
end AdS5CFT4.Perturbative.ThermalHard
