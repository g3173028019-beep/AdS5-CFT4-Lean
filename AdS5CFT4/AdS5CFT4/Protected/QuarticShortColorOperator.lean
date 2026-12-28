import AdS5CFT4.Protected.QuarticShortHessianMeasure
import AdS5CFT4.Protected.GiantHHLColorOperators

/-! The independent contiguous and alternating original color loops
of the single quartic trace. This extends their selected giant-
column calculations to all Cartesian center-ground long polynomials.
The index placements are fixed by the original daggered trace loop;
no arbitrary Hessian tensor ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Protected.GiantHHL.Color (adjacent alternating)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_conj inner_sum_right)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def contiguousShort(F G:P N):ℂ:=∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,
 quartetPair (b,a) (c,b) (c,d) (d,a) F G
def alternatingShort(F G:P N):ℂ:=∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,
 quartetPair (b,a) (d,c) (b,c) (d,a) F G

def singleShortQuartic(F G:P N):ℂ:=4*contiguousShort F G+2*alternatingShort F G

lemma two_derivative_adj(e f:Edge N)(F H:P N):
 Gaussian.inner (pderiv f (pderiv e F)) H=Gaussian.inner F (X e*(X f*H)):=by
 rw [←inner_conj,←actual_adjoint,←actual_adjoint,inner_conj]

theorem contiguous_full_operator(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 contiguousShort F G=Gaussian.inner F (adjacent G):=by
 unfold contiguousShort adjacent
 simp_rw [quartetPair_hessian _ _ _ _ F G hf hg,two_derivative_adj,inner_sum_right]
 -- actual index cycle (a,b,c,d) -> (c,d,a,b)
 conv_lhs => arg 2;ext a;rw [sum_comm]
 conv_lhs => rw [sum_comm]
 conv_lhs => arg 2;ext c;arg 2;ext a;rw [sum_comm]
 conv_lhs => arg 2;ext c;rw [sum_comm]
 apply sum_congr rfl;intro c hc
 apply sum_congr rfl;intro d hd
 apply sum_congr rfl;intro a ha
 apply sum_congr rfl;intro b hb
 rw [pderiv_comm (c,b) (b,a)]

theorem alternating_full_operator(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 alternatingShort F G=Gaussian.inner F (alternating G):=by
 unfold alternatingShort alternating
 simp_rw [quartetPair_hessian _ _ _ _ F G hf hg,two_derivative_adj,inner_sum_right]
 -- actual cycle (a,b,c,d) -> (b,c,d,a)
 conv_lhs => rw [sum_comm]
 conv_lhs => arg 2;ext b;rw [sum_comm]
 conv_lhs => arg 2;ext b;arg 2;ext c;rw [sum_comm]

theorem actual_singleShort_operator(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0):
 singleShortQuartic F G=4*Gaussian.inner F (adjacent G)+2*Gaussian.inner F (alternating G):=by
 rw [singleShortQuartic,contiguous_full_operator F G hf hg,alternating_full_operator F G hf hg]

#print axioms contiguous_full_operator
#print axioms alternating_full_operator
#print axioms actual_singleShort_operator
end AdS5CFT4.Protected.OneBridge
