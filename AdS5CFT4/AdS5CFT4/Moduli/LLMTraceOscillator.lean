import AdS5CFT4.Protected.QuadraticTraceSplit
import AdS5CFT4.Protected.NumberPrimary
/-! Exact finite-N chiral-oscillator sum rules in the original N²-entry
complex SYM Gaussian. The quadratic single trace has a number-dependent
commutator rather than a central oscillator relation. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open AdS5CFT4.Protected
open TraceSplit AdS5CFT4.Perturbative.BargmannTransport
open Matrix MvPolynomial Finset MeasureTheory
open scoped ComplexConjugate BigOperators
theorem one_comm {N:ℕ}(F:P N):
    centerDeriv (tr N 1*F)-tr N 1*centerDeriv F=N • F:=by
  have e(i:Fin N):pderiv (i,i) (tr N 1)=(1:P N):=by
    have v:=derivative_trace (N:=N) i i 0
    simp [pow_zero] at v;exact v
  unfold centerDeriv;rw [mul_sum];simp_rw [pderiv_mul,e,one_mul]
  simp [sum_add_distrib,add_comm,mul_comm]
theorem center_adjoint {N:ℕ}(F G:P N):Gaussian.inner (tr N 1*F) G=Gaussian.inner F (centerDeriv G):=by
  have t:tr N 1=∑i:Fin N,X (i,i):=by simp [tr,mat,Matrix.trace,Matrix.diag]
  rw [t,sum_mul,inner_sum_left,centerDeriv,inner_sum_right];simp_rw [actual_adjoint]

theorem adjoint_reverse {N:ℕ}(F G:P N)(d:ℕ)(D:P N→P N)
    (adj:∀f g,Gaussian.inner (tr N d*f) g=Gaussian.inner f (D g)):
    Gaussian.inner F (tr N d*G)=Gaussian.inner (D F) G:=by
  rw [←inner_conj,adj,inner_conj]
theorem norm_balance {N:ℕ}(F:P N)(d:ℕ)(D:P N→P N)
    (adj:∀f g,Gaussian.inner (tr N d*f) g=Gaussian.inner f (D g)):
    Gaussian.inner (tr N d*F) (tr N d*F)-Gaussian.inner (D F) (D F)=
      Gaussian.inner F (D (tr N d*F)-tr N d*D F):=by
  rw [adj,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,adjoint_reverse _ _ _ _ adj]
theorem center_response {N:ℕ}(F:P N):
    Gaussian.inner (tr N 1*F) (tr N 1*F)-Gaussian.inner (centerDeriv F) (centerDeriv F)=
      (N:ℂ)*Gaussian.inner F F:=by rw [norm_balance _ _ _ center_adjoint,one_comm,NumberPrimary.inner_nsmul]
theorem double_local {N:ℕ}(F:P N)(i j:Fin N):
    pderiv (j,i) (pderiv (i,j) (tr N 2*F))=
      2*F+2*(X (i,j)*pderiv (i,j) F)+2*(X (j,i)*pderiv (j,i) F)+
      tr N 2*pderiv (j,i) (pderiv (i,j) F):=by
  have dt (a b:Fin N):pderiv (a,b) (tr N 2)=2*X (b,a):=by
    rw [derivative_trace (k:=1)];simp [mat,two_nsmul]
  have d2:pderiv (j,i) (2:P N)=0:=by rw [show (2:P N)=(1:P N)+1 by norm_num,map_add,pderiv_one,zero_add]
  simp only [pderiv_mul,map_add,dt,pderiv_X_self,d2,mul_one,zero_mul,zero_add]
  ring

theorem quadratic_comm {N J:ℕ}(F:P N)(h:F.IsHomogeneous J):
    lap (tr N 2*F)-tr N 2*lap F=(4*J+2*N^2) • F:=by
  have eu:(∑i:Fin N,∑j:Fin N,(X (i,j):P N)*pderiv (i,j) F)=J • F:=by
    simpa only [Fintype.sum_prod_type] using h.sum_X_mul_pderiv
  have rev:(∑i:Fin N,∑j:Fin N,(X (j,i):P N)*pderiv (j,i) F)=J • F:=by rw [sum_comm];exact eu
  unfold lap
  simp only [double_local,sum_add_distrib,←mul_sum,eu,rev,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring
theorem quadratic_response {N J:ℕ}(F:P N)(h:F.IsHomogeneous J):
    Gaussian.inner (tr N 2*F) (tr N 2*F)-Gaussian.inner (lap F) (lap F)=
      (4*(J:ℂ)+2*(N:ℂ)^2)*Gaussian.inner F F:=by
  rw [norm_balance _ _ _ TraceSplit.adjoint,quadratic_comm _ h,NumberPrimary.inner_nsmul];push_cast;rfl
#print axioms center_response
#print axioms quadratic_response
end AdS5CFT4.Moduli.LLM.Edge
