import AdS5CFT4.Localization.GapLaguerreRank
/-! # Christoffel–Darboux diagonal and exact differential bridge
For the actual finite Laguerre traces A_N and square sum S_N,
N L_(N−1)^2 − u A_N A_(N−1) is the discrete CD primitive.
In addition S_N'+S_N=A_N² as an honest polynomial identity.
Thus the exchange derivative of the Hermite Fermi sea is one
antiderivative below the direct channel in the variable u=t².
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.GapRank
def l(n:ℕ)(u:ℝ):ℝ:=(LP n).eval u
def a(n:ℕ)(u:ℝ):ℝ:=(AP n).eval u
def b(n:ℕ)(u:ℝ):ℝ:=(AP n).derivative.eval u
def s (n:ℕ)(u:ℝ):ℝ:=∑j∈range n,(l j u)^2

theorem l_step(n:ℕ)(u:ℝ):(n+1:ℝ)*(l (n+1) u-l n u)=u*a (n+1) u:=by
  have H:=congrArg (Polynomial.eval u) (LP_delta n)
  simpa [l,a] using H
theorem a_step(n:ℕ)(u:ℝ):a (n+1) u=a n u+l n u:=by
  have H:=congrArg (Polynomial.eval u) (AP_succ n)
  simpa [l,a] using H
theorem a_prev(n:ℕ)(u:ℝ):u*b (n+1) u=(n:ℝ)*a (n+1) u-(n+1:ℝ)*a n u:=by
  have H:=congrArg (Polynomial.eval u) (AP_prev n)
  simpa [b,a] using H

theorem s_CD(n:ℕ)(u:ℝ):s (n+1) u=(n+1:ℝ)*(l n u)^2-u*a (n+1) u*a n u:=by
  induction n with
  | zero=>simp [s,l,a,LP_zero,AP_zero]
  | succ n ih=>
    rw [s,sum_range_succ]
    change s (n+1) u+(l (n+1) u)^2=_
    rw [ih]
    have P:=l_step n u
    have Q:=a_step n u
    have R:=a_step (n+1) u
    push_cast at R ⊢
    linear_combination (norm:=ring_nf) -(l n u+l (n+1) u)*P+u*a (n+1) u*(Q+R)

theorem a_deriv(n:ℕ)(u:ℝ):HasDerivAt (a n) (b n u) u:=(AP n).hasDerivAt u

theorem b_ode(n:ℕ)(u:ℝ):
    u*(AP (n+1)).derivative.derivative.eval u+(u+2)*b (n+1) u=(n:ℝ)*a (n+1) u:=by
  have H:=congrArg (Polynomial.eval u) (AP_ode n)
  simpa [b,a] using H

theorem s_formula(n:ℕ)(u:ℝ):
    s (n+1) u=((1-(n:ℝ)*u)*(a (n+1) u)^2+u*(u+2)*a (n+1) u*b (n+1) u+
      u^2*(b (n+1) u)^2)/(n+1:ℝ):=by
  rw [s_CD]
  have P:=a_prev n u
  have Q:=a_step n u
  have ne:(n+1:ℝ)≠0:=by positivity
  have E:a n u=((n:ℝ)*a (n+1) u-u*b (n+1) u)/(n+1):=by
    apply (eq_div_iff ne).mpr
    linarith
  have H:l n u=(a (n+1) u+u*b (n+1) u)/(n+1):=by
    apply (eq_div_iff ne).mpr
    linear_combination -P+(n+1:ℝ)*(-Q)
  rw [E,H]
  field_simp
  ring

theorem s_deriv(n:ℕ)(u:ℝ):HasDerivAt (s n) ((a n u)^2-s n u) u:=by
  unfold s
  have A:HasDerivAt (fun x:ℝ↦∑j∈range n,(l j x)^2)
      (∑j∈range n,2*l j u*a j u) u:=by
    apply HasDerivAt.fun_sum
    intro j _
    have H:HasDerivAt (l j) (a j u) u:=by
      unfold a l
      rw [←LP_derivative]
      exact (LP j).hasDerivAt u
    convert H.pow 2 using 1 <;> ring
  apply A.congr_deriv
  clear A
  induction n with
  | zero=>simp [a,AP_zero]
  | succ n ih=>
    rw [a_step,sum_range_succ (f:=fun j↦(l j u)^2),sum_range_succ (f:=fun j↦2*l j u*a j u),ih]
    ring
#print axioms s_CD
#print axioms s_formula
#print axioms s_deriv
end AdS5CFT4.Localization.GapRank
