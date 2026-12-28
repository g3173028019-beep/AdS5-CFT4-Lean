import AdS5CFT4.Localization.GapLaplaceMeasure
import AdS5CFT4.Localization.GapLaguerreCD
/-! # Actual direct and exchange channels in the same Gaussian source
The square source u=t² converts the genuine exchange derivative into
e^u S_N. Its second u-derivative is exactly the direct channel e^u A_N².
All ordinary source derivatives below are at real t (including t=0),
avoiding a square-root chart singularity.
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.GapRank

theorem l_eval(n:ℕ)(u:ℝ):l n u=(laguerre n).eval (-u):=by
  unfold l LP
  rw [laguerre_negative,Polynomial.eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  apply sum_congr rfl
  intro j _
  ring

theorem a_sum(n:ℕ)(u:ℝ):a n u=∑j∈range n,l j u:=by
  unfold a l
  rw [AP_sum,eval_finsetSum]

theorem g_diag(n:ℕ)(t:ℝ):g n n t/(n.factorial:ℝ)=exp (t^2/2)*l n (t^2):=by
  rw [l_eval]
  exact orbital_laguerre n t

theorem q_diag(n:ℕ)(t:ℝ):q n n t=exp (t^2)*(l n (t^2))^2:=by
  have A:=g_diag n t
  have B:=g_diag n (-t)
  simp only [neg_sq] at B
  rw [q,show g n n t*g n n (-t)/(n.factorial*n.factorial:ℝ)=
    (g n n t/(n.factorial:ℝ))*(g n n (-t)/(n.factorial:ℝ)) by ring,A,B,
    mul_mul_mul_comm,←exp_add,show t^2/2+t^2/2=t^2 by ring]
  ring

theorem direct_shape(N:ℕ)(t:ℝ):direct N t=exp (t^2)*(a N (t^2))^2:=by
  unfold direct
  simp_rw [g_diag,neg_sq,←mul_sum,←a_sum]
  rw [mul_mul_mul_comm,←exp_add,show t^2/2+t^2/2=t^2 by ring]
  ring

def eTrace(N:ℕ)(t:ℝ):ℝ:=exp (t^2)*s N (t^2)
def dTrace(N:ℕ)(t:ℝ):ℝ:=exp (t^2)*(a N (t^2))^2

theorem exchange_source(n:ℕ)(t:ℝ):HasDerivAt (exchange (n+1)) (2*t*eTrace (n+1) t) t:=by
  have H:=exchange_derivative_diagonal n t
  simp_rw [q_diag,←mul_sum] at H
  exact H

theorem eTrace_source(N:ℕ)(t:ℝ):HasDerivAt (eTrace N) (2*t*dTrace N t) t:=by
  have U:HasDerivAt (fun x:ℝ↦x^2) (2*t) t:=by
    convert (hasDerivAt_id' t).pow 2 using 1 <;>ring
  have H:HasDerivAt (fun x:ℝ↦s N (x^2)) (((a N (t^2))^2-s N (t^2))*(2*t)) t:=
    by simpa only [Function.comp_def] using (s_deriv N (t^2)).comp t U
  have E:=U.exp.mul H
  apply E.congr_deriv
  unfold dTrace
  ring

theorem dTrace_source(N:ℕ)(t:ℝ):
    HasDerivAt (dTrace N) (2*t*exp (t^2)*((a N (t^2))^2+2*a N (t^2)*b N (t^2))) t:=by
  have U:HasDerivAt (fun x:ℝ↦x^2) (2*t) t:=by
    convert (hasDerivAt_id' t).pow 2 using 1 <;>ring
  have H:HasDerivAt (fun x:ℝ↦a N (x^2)) (b N (t^2)*(2*t)) t:=
    by simpa only [Function.comp_def] using (a_deriv N (t^2)).comp t U
  apply (U.exp.mul (H.pow 2)).congr_deriv
  simp only [Pi.pow_apply]
  ring

theorem exchange_zero(N:ℕ):exchange N 0=(N:ℝ):=by
  unfold exchange
  have E(i j:ℕ):q i j 0=if i=j then 1 else 0:=by
    unfold q g
    rw [neg_zero,hermiteGram_zero_source]
    split_ifs with h
    · subst j
      simp [Nat.factorial_ne_zero]
    · simp
  simp_rw [E]
  simp
  rw [filter_true_of_mem (fun j hj↦mem_range.mp hj),card_range]

#print axioms direct_shape
#print axioms exchange_source
#print axioms eTrace_source
#print axioms dTrace_source
#print axioms exchange_zero
end AdS5CFT4.Localization.GapRank
