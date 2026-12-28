import AdS5CFT4.Moduli.LLMRadialMatrixCalculus
import AdS5CFT4.Moduli.LLMTraceOscillator
/-! A single first-order word generator and its true N²-entry Bargmann
adjoint. Commutation with the already-calculated radial Laplacian gives
the adjoint *without* all-order radial-derivative assumptions. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr lap mat centerDeriv P)
open AdS5CFT4.Protected (Gaussian.inner)
open AdS5CFT4.Perturbative.BargmannTransport
open scoped BigOperators

def term {N:ℕ}(F:P N)(i l j:Fin N):P N:=X (i,l)*(X (l,j)*pderiv (i,j) F)
def back {N:ℕ}(F:P N)(i l j:Fin N):P N:=X (i,j)*pderiv (l,j) (pderiv (i,l) F)
def W {N:ℕ}(F:P N):P N:=∑i:Fin N,∑l:Fin N,∑j:Fin N,term F i l j
def Wstar {N:ℕ}(F:P N):P N:=∑i:Fin N,∑l:Fin N,∑j:Fin N,back F i l j
theorem word_direction {N:ℕ}(F:P N):W F=direction 2 F:=by
  unfold W direction;simp only [pow_two,Matrix.mul_apply,sum_mul]
  apply sum_congr rfl;intro i _;rw [sum_comm];simp only [term,mat,mul_assoc]
theorem measured_D {α:Type*}[Fintype α](a:α)(F G:MvPolynomial α ℂ):
    AdS5CFT4.Protected.Gaussian.inner (pderiv a F) G =
      AdS5CFT4.Protected.Gaussian.inner F (X a*G):=by
  rw [←inner_conj,←actual_adjoint,inner_conj]
theorem term_adj {N:ℕ}(i l j:Fin N)(F G:P N):
    AdS5CFT4.Protected.Gaussian.inner (term F i l j) G=
      AdS5CFT4.Protected.Gaussian.inner F (back G i l j):=by
  rw [term,actual_adjoint,actual_adjoint,measured_D,back]
theorem W_adjoint {N:ℕ}(F G:P N):
    AdS5CFT4.Protected.Gaussian.inner (W F) G=AdS5CFT4.Protected.Gaussian.inner F (Wstar G):=by
  unfold W Wstar;simp only [inner_sum_left,inner_sum_right,term_adj]
theorem lap_X {N:ℕ}(i j:Fin N)(F:P N):lap (X (i,j)*F)=X (i,j)*lap F+2*pderiv (j,i) F:=by
  rw [matrix_lap_product]
  have q:lap (X (i,j):P N)=0:=by
    simp [lap,pderiv_X,Pi.single_apply,apply_ite (pderiv _)]
  rw [q,zero_mul,zero_add];congr 2
  unfold pair;rw [sum_eq_single i]
  · simp [pderiv_X,Pi.single_apply,Prod.ext_iff,ite_mul,eq_comm]
  · intro a _ ne;simp [pderiv_X,Pi.single_apply,Prod.ext_iff,ite_mul,Ne.symm ne]
  · simp
theorem lap_D {N:ℕ}(i j:Fin N)(F:P N):lap (pderiv (i,j) F)=pderiv (i,j) (lap F):=by
  unfold lap;simp only [map_sum]
  apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _
  rw [pderiv_comm (a,b) (i,j),pderiv_comm (b,a) (i,j)]
theorem lap_sum {N:ℕ}{A:Type*}(s:Finset A)(F:A→P N):lap (∑a∈s,F a)=∑a∈s,lap (F a):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [lap]
  | insert a s n ih=>rw [sum_insert n,sum_insert n,←ih];simp [lap,sum_add_distrib]
theorem local_comm {N:ℕ}(i l j:Fin N)(F:P N):
    lap (term F i l j)=term (lap F) i l j+
      2*back F i j l+2*back F l i j+(if i=j then 2*pderiv (i,j) F else 0):=by
  simp only [term,lap_X,lap_D,pderiv_mul,pderiv_X,Pi.single_apply,Prod.ext_iff,
    true_and,and_true,back]
  rw [pderiv_comm (l,i) (i,j)]
  by_cases h:i=j <;> simp [h,eq_comm] <;> ring
theorem center_dir {N:ℕ}(F:P N):direction 0 F=centerDeriv F:=by
  simp [direction,Matrix.one_apply,centerDeriv,ite_mul]
theorem true_matrix_lower {N:ℕ}(F:P N):
    lap (W F)-W (lap F)-(2*(N:P N))*centerDeriv F=4*Wstar F:=by
  have a:(∑i:Fin N,∑l:Fin N,∑j:Fin N,back F i j l)=Wstar F:=by
    unfold Wstar;apply sum_congr rfl;intro i _;rw [sum_comm]
  have b:(∑i:Fin N,∑l:Fin N,∑j:Fin N,back F l i j)=Wstar F:=by
    unfold Wstar;rw [sum_comm]
  have c:(∑i:Fin N,∑l:Fin N,∑j:Fin N,if i=j then 2*pderiv (i,j) F else 0)=
      (2*(N:P N))*centerDeriv F:=by
    simp [centerDeriv,←mul_sum,mul_assoc,mul_left_comm]
  simp only [W,lap_sum,local_comm,sum_add_distrib,←mul_sum,a,b,c];ring
#print axioms W_adjoint
#print axioms true_matrix_lower
end AdS5CFT4.Moduli.LLM.Radial
