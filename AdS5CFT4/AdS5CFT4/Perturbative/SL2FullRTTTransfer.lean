import AdS5CFT4.Perturbative.SL2FullRTTMonodromy
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Genuine commuting noncompact transfer matrices for every length.
Only the scalar auxiliary R may be cyclically moved under the
operator-valued trace; arbitrary physical entries need not commute. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.FullRTT
open Matrix Complex

theorem swap_sq {A:Type*}[Semiring A]:
    (auxSwap:Both A)*auxSwap=(1:Both A):=by
  ext p q
  rw [swap_left]
  by_cases h:p=q <;> simp [auxSwap,flip_flip,Matrix.one_apply,h]

theorem R_mul_neg {A:Type*}[Ring A][Algebra ℂ A](d:ℂ):
    (auxR d:Both A)*auxR (-d)=-(d^2+1) • (1:Both A):=by
  unfold auxR
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  simp only [smul_add,smul_smul,swap_sq,I_mul_I]
  module

theorem R_tr_cyclic {A:Type*}[Ring A][Algebra ℂ A](d:ℂ)(M:Both A):
    Matrix.trace ((auxR d:Both A)*M)=Matrix.trace (M*auxR d):=by
  unfold Matrix.trace
  simp only [Matrix.diag,R_left,R_right,Fintype.sum_prod_type,Fin.sum_univ_two,flip]
  abel

theorem R_trace_intertwine {A:Type*}[Ring A][Algebra ℂ A](d:ℂ)(X Y:Both A)
    (h:d^2+1≠0)(E:(auxR d:Both A)*X=Y*auxR d):
    Matrix.trace X=Matrix.trace Y:=by
  have N:-(d^2+1)≠0:=neg_ne_zero.mpr h
  have H:Matrix.trace ((auxR (-d):Both A)*(auxR d*X))=
      Matrix.trace ((auxR d:Both A)*(auxR (-d)*Y)):=by
    rw [E,←mul_assoc,R_tr_cyclic,mul_assoc]
  rw [←mul_assoc,←mul_assoc,R_mul_neg d] at H
  have G:(auxR (-d):Both A)*auxR d=-(d^2+1) • (1:Both A):=by
    simpa [neg_sq] using (R_mul_neg (A:=A) (-d))
  rw [G,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,Matrix.trace_smul,Matrix.trace_smul] at H
  exact (smul_right_injective A N) H

theorem trace12 {A:Type*}[Semiring A](M N:Aux A):
    Matrix.trace (lift1 M*lift2 N)=Matrix.trace M*Matrix.trace N:=by
  simp [Matrix.trace,lift12_apply,Fintype.sum_prod_type,Fin.sum_univ_two,mul_add,add_mul,add_assoc] <;> abel

theorem trace21 {A:Type*}[Semiring A](M N:Aux A):
    Matrix.trace (lift2 N*lift1 M)=Matrix.trace N*Matrix.trace M:=by
  simp [Matrix.trace,lift21_apply,Fintype.sum_prod_type,Fin.sum_univ_two,mul_add,add_mul] <;> abel

def transfer (n:ℕ)(u:ℂ):Op n:=Matrix.trace (fullMono n u)

theorem actual_transfer_commute (n:ℕ)(u v:ℂ)(h:(u-v)^2+1≠0):
    Commute (transfer n u) (transfer n v):=by
  have H:=R_trace_intertwine (u-v) _ _ h (actual_full_RTT n u v)
  rw [trace12,trace21] at H
  exact H

theorem actual_real_transfer_commute (n:ℕ)(u v:ℝ):
    Commute (transfer n (u:ℂ)) (transfer n (v:ℂ)):=by
  apply actual_transfer_commute
  have h:0<(u-v)^2+1:=by positivity
  exact_mod_cast ne_of_gt h

#print axioms R_mul_neg
#print axioms R_tr_cyclic
#print axioms actual_transfer_commute
#print axioms actual_real_transfer_commute
end AdS5CFT4.Perturbative.SL2.FullRTT
