import AdS5CFT4.Localization.GapLaplaceChannels
import AdS5CFT4.Localization.GapLaguerreRecurrence
/-! # The true direct and exchange rank residuals cancel
Use t on the whole real source line, not a singular sqrt chart.
The exchange identity is proved by zero derivative AND its true
zero-source factorial normalization. The direct identity is the
independent finite polynomial Laguerre rank algebra.
-/
noncomputable section
open Real Polynomial Finset
namespace AdS5CFT4.Localization.GapRank

def source(n:ℕ)(t:ℝ):ℝ:=-t^2*exp (t^2)*a (n+2) (t^2)*da n (t^2)
def directL(N:ℕ)(t:ℝ):ℝ:=
    exp (t^2)*((t^2)^2*((a N (t^2))^2+4*a N (t^2)*b N (t^2)+2*(b N (t^2))^2+
      2*a N (t^2)*(AP N).derivative.derivative.eval (t^2))+
      2*t^2*((a N (t^2))^2+2*a N (t^2)*b N (t^2)))
def exchangeL(N:ℕ)(t:ℝ):ℝ:=t^4*dTrace N t+2*t^2*eTrace N t

theorem direct_rank(n:ℕ)(t:ℝ):
    R n (dTrace (n+3) t) (dTrace (n+2) t) (dTrace (n+1) t)-directL (n+2) t=source n t:=by
  have H:=direct_algebra n (t^2)
  unfold R dTrace directL source A2 at *
  linear_combination (norm:=ring_nf) exp (t^2)*H

theorem source_deriv(n:ℕ)(t:ℝ):
    HasDerivAt (source n) (-2*t*exp (t^2)*
      ((1+t^2)*a (n+2) (t^2)*da n (t^2)+t^2*b (n+2) (t^2)*da n (t^2)+
        t^2*a (n+2) (t^2)*db n (t^2))) t:=by
  have U:HasDerivAt (fun x:ℝ↦ x^2) (2*t) t:=by convert (hasDerivAt_id' t).pow 2 using 1 <;>ring
  have A(k:ℕ):HasDerivAt (fun x:ℝ↦a k (x^2)) (b k (t^2)*(2*t)) t:=
    by simpa only [Function.comp_def] using (a_deriv k (t^2)).comp t U
  unfold source da db
  apply ((U.neg.mul U.exp).mul (A (n+2)) |>.mul ((A (n+3)).sub (A (n+1)))).congr_deriv
  simp only [Pi.neg_apply,Pi.mul_apply,Pi.sub_apply]
  ring

theorem exchangeL_deriv(N:ℕ)(t:ℝ):
    HasDerivAt (exchangeL N) (2*t*exp (t^2)*
      ((t^2)^2*((a N (t^2))^2+2*a N (t^2)*b N (t^2))+4*t^2*(a N (t^2))^2+2*s N (t^2))) t:=by
  have U:HasDerivAt (fun x:ℝ↦x^2) (2*t) t:=by convert (hasDerivAt_id' t).pow 2 using 1 <;>ring
  have V:HasDerivAt (fun x:ℝ↦x^4) (4*t^3) t:=by convert (hasDerivAt_id' t).pow 4 using 1 <;>ring
  have H:HasDerivAt (fun x:ℝ↦2*x^2) (2*(2*t)) t:=U.const_mul 2
  unfold exchangeL
  apply ((V.mul (dTrace_source N t)).add (H.mul (eTrace_source N t))).congr_deriv
  unfold dTrace eTrace
  ring

theorem exchange_rank(n:ℕ)(t:ℝ):
    R n (exchange (n+3) t) (exchange (n+2) t) (exchange (n+1) t)-exchangeL (n+2) t=source n t:=by
  let f:=fun x:ℝ↦R n (exchange (n+3) x) (exchange (n+2) x) (exchange (n+1) x)-
    exchangeL (n+2) x-source n x
  have D:∀x:ℝ,HasDerivAt f 0 x:=by
    intro x
    have P:=((exchange_source (n+2) x).const_mul ((n+2:ℝ)*(n+1))).sub
      ((exchange_source (n+1) x).const_mul (2*((n+2:ℝ)^2-1)))
    have Q:=P.add ((exchange_source n x).const_mul ((n+2:ℝ)*(n+3)))
    have H:=exchange_algebra n (x^2)
    unfold R at H
    have Z:=((Q.sub (exchangeL_deriv (n+2) x)).sub (source_deriv n x))
    unfold f R
    apply Z.congr_deriv
    unfold eTrace at *
    linear_combination (norm:=ring_nf) 2*x*exp (x^2)*H
  have H0:f 0=0:=by
    unfold f R exchangeL source
    simp only [exchange_zero,zero_pow (by norm_num:4≠0),zero_pow (by norm_num:2≠0),zero_mul,neg_zero,sub_zero]
    push_cast
    ring
  have C:=is_const_of_deriv_eq_zero (f:=f) (fun x↦(D x).differentiableAt) (fun x↦(D x).deriv)
  have E:=C t 0
  rw [H0] at E
  unfold f at E
  linarith

#print axioms direct_rank
#print axioms exchange_rank
end AdS5CFT4.Localization.GapRank
