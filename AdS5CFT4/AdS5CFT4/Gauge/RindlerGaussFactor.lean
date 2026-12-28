import AdS5CFT4.Gauge.RindlerKGCompact
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! Genuine logarithmic prefactor x^A(1−x)^B and both derivative
jets on 0<x<1. Powers use the real positive logarithm followed by
complex exponential, so the selected ingoing and boundary branches
are fixed from the beginning. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set Polynomial
open scoped Polynomial
def powerFactor(A B:ℂ)(x:ℝ):ℂ:=Complex.exp (A*(Real.log x:ℂ)+B*(Real.log (1-x):ℂ))
def logRate(A B:ℂ)(x:ℝ):ℂ:=A/(x:ℂ)-B/(1-(x:ℂ))
def logRateD(A B:ℂ)(x:ℝ):ℂ:= -A/(x:ℂ)^2-B/(1-(x:ℂ))^2
theorem factor_jet(A B:ℂ){x:ℝ}(H:x∈Ioo (0:ℝ) 1):
    HasDerivAt (powerFactor A B) (powerFactor A B x*logRate A B x) x:=by
  have Q:0<1-x:=sub_pos.mpr H.2
  have U:=((Real.hasDerivAt_log H.1.ne').ofReal_comp).const_mul A
  -- The second positive real logarithm uses derivative −1.
  have W:HasDerivAt (fun t:ℝ=>(Real.log (1-t):ℂ)) (-(1-(x:ℂ))⁻¹) x:=by
    have T':HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by simpa only [neg_one_mul,mul_one] using ((hasDerivAt_id' x).const_sub 1)
    have K:=((Real.hasDerivAt_log Q.ne').comp x T').ofReal_comp
    convert K using 1
    · rfl
    · push_cast;ring
  apply ((U.fun_add (W.const_mul B)).cexp).congr_deriv
  unfold powerFactor logRate
  push_cast
  simp only [div_eq_mul_inv]
  ring
theorem rate_jet(A B:ℂ){x:ℝ}(H:x∈Ioo (0:ℝ) 1):
    HasDerivAt (logRate A B) (logRateD A B x) x:=by
  have X:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 x:=(hasDerivAt_id' x).ofReal_comp
  have Z:HasDerivAt (fun x:ℝ=>1-(x:ℂ)) (-1) x:=by simpa only [neg_one_mul,mul_one] using X.const_sub (1:ℂ)
  have Q:(1-(x:ℂ))≠0:=sub_ne_zero.mpr (by exact_mod_cast H.2.ne')
  have N:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr H.1.ne'
  unfold logRate logRateD
  apply (((hasDerivAt_const x A).div X N).sub ((hasDerivAt_const x B).div Z Q)).congr_deriv
  ring
theorem poly_eval_jet(P:ℂ[X])(x:ℝ):
    HasDerivAt (fun t:ℝ=>P.eval (t:ℂ)) (P.derivative.eval (x:ℂ)) x:=by
  have X:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=(hasDerivAt_id' x).ofReal_comp
  have H:=((P.hasDerivAt (x:ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x X
  apply H.congr_deriv
  simp
def factored(P:ℂ[X])(A B:ℂ)(x:ℝ):ℂ:=powerFactor A B x*P.eval (x:ℂ)
def factoredD(P:ℂ[X])(A B:ℂ)(x:ℝ):ℂ:=
  powerFactor A B x*(logRate A B x*P.eval (x:ℂ)+P.derivative.eval (x:ℂ))
def factoredDD(P:ℂ[X])(A B:ℂ)(x:ℝ):ℂ:=
  powerFactor A B x*((logRate A B x^2+logRateD A B x)*P.eval (x:ℂ)+
    2*logRate A B x*P.derivative.eval (x:ℂ)+P.derivative.derivative.eval (x:ℂ))
theorem factored_jet(P:ℂ[X])(A B:ℂ){x:ℝ}(H:x∈Ioo (0:ℝ) 1):
    HasDerivAt (factored P A B) (factoredD P A B x) x:=by
  unfold factored factoredD
  apply ((factor_jet A B H).fun_mul (poly_eval_jet P x)).congr_deriv
  ring
theorem factoredD_jet(P:ℂ[X])(A B:ℂ){x:ℝ}(H:x∈Ioo (0:ℝ) 1):
    HasDerivAt (factoredD P A B) (factoredDD P A B x) x:=by
  unfold factoredD factoredDD
  have T:=((rate_jet A B H).fun_mul (poly_eval_jet P x)).fun_add (poly_eval_jet P.derivative x)
  apply ((factor_jet A B H).fun_mul T).congr_deriv
  ring
def factoredMode(P:ℂ[X])(A B:ℂ):CompactMode where
  F:=factored P A B
  B:=factoredD P A B
  C:=factoredDD P A B
  Fjet:=fun _ H=>factored_jet P A B H
  Bjet:=fun _ H=>factoredD_jet P A B H
#print axioms factoredMode
end AdS5CFT4.Gauge.Rindler
