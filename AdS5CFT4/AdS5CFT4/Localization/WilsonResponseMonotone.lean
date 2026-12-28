import AdS5CFT4.Localization.WilsonResponseStieltjes
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! Exact alternating derivatives of the actual finite-rank nonlinear
response. The positive pole locations give all-order sign information,
not merely analyticity around the origin. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonZeros

def grad(n m:ℕ)(x:ℝ):ℝ:=
    ∑r∈rootSet n,((m+1).factorial:ℝ)*sPole n r/(x+sPole n r)^(m+2)

lemma deriv_remainder(n:ℕ){x:ℝ}(X:0<x):
    HasDerivAt (remainder n) (grad n 0 x) x:=by
  unfold remainder grad
  apply HasDerivAt.fun_sum
  intro r R
  have S:0<sPole n r:=sPole_pos n R
  have Q:HasDerivAt (fun y:ℝ=>y+sPole n r) 1 x:=by
    simpa using (hasDerivAt_id' x).add_const (sPole n r)
  have A:=(hasDerivAt_id' x).div Q (add_pos X S).ne'
  convert A using 1
  simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,one_mul,mul_one]
  ring_nf

lemma grad_succ(n m:ℕ){x:ℝ}(X:0<x):
    HasDerivAt (grad n m) (-grad n (m+1) x) x:=by
  unfold grad
  rw [←sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro r R
  let s:=sPole n r
  have S:0<s:=sPole_pos n R
  have Q:HasDerivAt (fun y:ℝ=>y+s) 1 x:=by
    simpa using (hasDerivAt_id' x).add_const s
  have H:=add_pos X S
  have A:=(hasDerivAt_const x (((m+1).factorial:ℝ)*s)).div (Q.pow (m+2)) (pow_ne_zero _ H.ne')
  convert A using 1
  change -(((m+1+1).factorial:ℝ)*s/(x+s)^(m+1+2))=
    (0*(x+s)^(m+2)-((m+1).factorial:ℝ)*s*(((m+2:ℕ):ℝ)*(x+s)^(m+2-1)*1))/((x+s)^(m+2))^2
  rw [Nat.factorial_succ,show m+2-1=m+1 by omega,show m+1+2=(m+1)+1+1 by omega,show m+2=(m+1)+1 by omega]
  simp only [pow_succ (x+s) (m+1),pow_succ (x+s) (m+1+1),zero_mul,zero_sub,mul_one]
  push_cast
  field_simp [H.ne',pow_ne_zero _ H.ne']
  <;> ring

theorem grad_positive{n:ℕ}(N:0<n)(m:ℕ){x:ℝ}(X:0<x):0<grad n m x:=by
  apply sum_pos
  · intro r R
    have S:=sPole_pos n R
    positivity
  · exact card_pos.mp (by rw [rootSet_card];exact N)

theorem alternating_jet(n m:ℕ){x:ℝ}(X:0<x):
    iteratedDeriv (m+1) (remainder n) x=(-1:ℝ)^m*grad n m x:=by
  induction m generalizing x with
  | zero=>simpa only [Nat.zero_add,pow_zero,one_mul,iteratedDeriv_one] using (deriv_remainder n X).deriv
  | succ m IH=>
    rw [iteratedDeriv_succ]
    have A: (iteratedDeriv (m+1) (remainder n)) =ᶠ[𝓝 x] (fun y=> (-1:ℝ)^m*grad n m y):=by
      filter_upwards [lt_mem_nhds X] with y Y
      exact IH Y
    rw [A.deriv_eq]
    rw [((grad_succ n m X).const_mul ((-1:ℝ)^m)).deriv,pow_succ]
    ring

theorem alternating_sign{n:ℕ}(N:0<n)(m:ℕ){x:ℝ}(X:0<x):
    0<(-1:ℝ)^m*iteratedDeriv (m+1) (remainder n) x:=by
  rw [alternating_jet n m X,←mul_assoc,←mul_pow]
  simpa using grad_positive N m X

theorem strict_increasing{n:ℕ}(N:0<n):StrictMonoOn (remainder n) (Set.Ioi 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x X
    exact (deriv_remainder n X).continuousAt.continuousWithinAt
  · intro x X
    have Y:0<x:=interior_subset X
    rw [(deriv_remainder n Y).deriv]
    exact grad_positive N 0 Y

theorem strict_concave{n:ℕ}(N:0<n):StrictConcaveOn ℝ (Set.Ioi 0) (remainder n):=by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi 0)
  · intro x X
    exact (deriv_remainder n X).continuousAt.continuousWithinAt
  · intro x X
    have H:=alternating_sign N 1 X
    norm_num [iteratedDeriv_succ,iteratedDeriv_one] at H
    exact H

#print axioms strict_concave
#print axioms alternating_jet
#print axioms alternating_sign
#print axioms strict_increasing
end AdS5CFT4.Localization.WilsonZeros
