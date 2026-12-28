import AdS5CFT4.Localization.GapLaplaceRank
/-! # True second source derivatives and the radial Euler operator -/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.GapRank

def direct1(N:ℕ)(t:ℝ):ℝ:=2*t*exp (t^2)*((a N (t^2))^2+2*a N (t^2)*b N (t^2))
def direct2(N:ℕ)(t:ℝ):ℝ:=
  2*exp (t^2)*((a N (t^2))^2+2*a N (t^2)*b N (t^2))+
    4*t^2*exp (t^2)*((a N (t^2))^2+4*a N (t^2)*b N (t^2)+2*(b N (t^2))^2+
      2*a N (t^2)*(AP N).derivative.derivative.eval (t^2))
def exchange1(N:ℕ)(t:ℝ):ℝ:=2*t*eTrace N t
def exchange2(N:ℕ)(t:ℝ):ℝ:=2*eTrace N t+4*t^2*dTrace N t

theorem direct1_hasDeriv(N:ℕ)(t:ℝ):HasDerivAt (direct1 N) (direct2 N t) t:=by
  have U:HasDerivAt (fun x:ℝ↦x^2) (2*t) t:=by convert (hasDerivAt_id' t).pow 2 using 1 <;>ring
  have A:HasDerivAt (fun x:ℝ↦a N (x^2)) (b N (t^2)*(2*t)) t:=by
    simpa only [Function.comp_def] using (a_deriv N (t^2)).comp t U
  have B0:HasDerivAt (b N) ((AP N).derivative.derivative.eval (t^2)) (t^2):=
    (AP N).derivative.hasDerivAt (t^2)
  have B:HasDerivAt (fun x:ℝ↦b N (x^2)) ((AP N).derivative.derivative.eval (t^2)*(2*t)) t:=by
    simpa only [Function.comp_def] using B0.comp t U
  have C:=((hasDerivAt_id' t).const_mul 2).mul U.exp
  have H:HasDerivAt (fun x:ℝ↦(a N (x^2))^2+2*a N (x^2)*b N (x^2))
    (2*a N (t^2)*(b N (t^2)*(2*t))+
      (2*(b N (t^2)*(2*t))*b N (t^2)+2*a N (t^2)*((AP N).derivative.derivative.eval (t^2)*(2*t)))) t:=by
    convert (A.pow 2).add ((A.const_mul 2).mul B) using 1 <;> ring
  unfold direct1
  apply (C.mul H).congr_deriv
  unfold direct2
  simp only [Pi.mul_apply]
  ring

theorem exchange1_hasDeriv(N:ℕ)(t:ℝ):HasDerivAt (exchange1 N) (exchange2 N t) t:=by
  unfold exchange1
  apply (((hasDerivAt_id' t).const_mul 2).mul (eTrace_source N t)).congr_deriv
  unfold exchange2
  ring

theorem directL_calc(N:ℕ)(t:ℝ):
    t^2/4*direct2 N t+3*t/4*direct1 N t=directL N t:=by
  unfold direct1 direct2 directL
  ring

theorem exchangeL_calc(N:ℕ)(t:ℝ):
    t^2/4*exchange2 N t+3*t/4*exchange1 N t=exchangeL N t:=by
  unfold exchange1 exchange2 exchangeL
  ring

#print axioms direct1_hasDeriv
#print axioms exchange1_hasDeriv
end AdS5CFT4.Localization.GapRank
