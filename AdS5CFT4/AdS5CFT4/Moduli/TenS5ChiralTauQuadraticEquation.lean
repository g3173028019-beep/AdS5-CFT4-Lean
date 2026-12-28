import AdS5CFT4.Protected.InternalG3TauCubicSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralTauQuadraticEquation
open Complex Finset AdS5CFT4.Protected.InternalG3Tau
open scoped BigOperators
def zeroForm(z:ℂ):Coeff:=fun J=>if J=∅ then z else 0
lemma actual_zero_pair(p q:ℂ):pairA 1 0 (zeroForm p) (zeroForm q)=p*q:=by
 unfold pairA
 rw [sum_eq_single ∅]
 · simp [zeroForm,eps]
 · intro J _ h
   have hc:J.card≠0:=by intro Z;exact h (Finset.card_eq_zero.mp Z)
   simp [hc]
 · simp
lemma pair_neg(b:ℝ)(n:ℕ)(W E:Coeff):pairS b n W (-E)= -pairS b n W E:=by
 unfold pairS;rw [←sum_neg_distrib]
 apply sum_congr rfl;intro J _;simp only [Pi.neg_apply];split_ifs <;>ring
/-- Same chirality, rather than opposite curl. On Euclidean
 S5 star is an isometry; the two factors of i produce minus. -/
lemma actual_same_curl(b mu:ℝ)(hb:b≠0)(W V D E:Coeff)
 (hd:∀J:Slot,J.card=3→D J=Complex.I*(mu:ℂ)*star2 b W J)
 (he:∀J:Slot,J.card=3→E J=Complex.I*(mu:ℂ)*star2 b V J):
 pairS b 3 D E= -(mu:ℂ)^2*pairS b 2 W V:=by
 have H:=opposite_curl_pair b mu hb W V D (-E) hd (by intro J h;rw [Pi.neg_apply,he J h];ring)
 rw [pair_neg] at H
 linear_combination -H
lemma actual_pair_radius(L:ℝ)(W V:Coeff):pairS L 2 W V=pairS 1 2 W V/(L:ℂ)^4:=by
 unfold pairS;rw [sum_div]
 apply sum_congr rfl;intro J _
 by_cases h:J.card=2 <;>simp [h] <;>ring
/-- Gφ has actual (1,2) slots dφ∧W and (0,3) slots φ dW.
 Lorentz orthonormal 5d coframe; unit angular coframe and physical
 radius L in pairS. µ=−3/L for the retained light chirality. -/
def cross(L:ℝ)(A P W V D E:Coeff)(p q:ℂ):ℂ:=
 bilinear10 1 L (actualG A W (zeroForm p) D) (actualG P V (zeroForm q) E)
theorem actual_cross(L:ℝ)(lp:0<L)(A P W V D E:Coeff)(p q K:ℂ)
 (hd:∀J:Slot,J.card=3→D J=Complex.I*((-3/L:ℝ):ℂ)*star2 L W J)
 (he:∀J:Slot,J.card=3→E J=Complex.I*((-3/L:ℝ):ℂ)*star2 L V J)
 (Kread:pairS 1 2 W V=K):cross L A P W V D E p q=
 (K/(L:ℂ)^4)*(pairA 1 1 A P-9*p*q/(L:ℂ)^2):=by
 unfold cross
 rw [actual_bilinear_split,actual_zero_pair,actual_same_curl L (-3/L) lp.ne' W V D E hd he,actual_pair_radius,Kread]
 push_cast;ring
/-- Literal raw ordered G·G coefficient of mixed φψ: 3! times
 the two equal polarized terms of the unbarred contraction. The
 self terms vanish in the selected angular family. -/
def rawMixed(L:ℝ)(A P W V D E:Coeff)(p q:ℂ):ℂ:=12*cross L A P W V D E p q
/-- Lift δτ=−i K φψ/(2L⁴). Its actual 10d product-rule wave row:
 (□5 φ)ψ+φ(□5 ψ)+2 g⁻¹(dφ,dψ), plus ∆S K=−12K. The
 latter angular eigenvalue is the preceding null quadratic on S5. -/
def waveLift(L:ℝ)(K p q boxp boxq dprod:ℂ):ℂ:=
 -Complex.I*K/(2*(L:ℂ)^4)*(boxp*q+p*boxq+2*dprod-12*p*q/(L:ℂ)^2)
theorem actual_nonlinear_cancellation(L:ℝ)(lp:0<L)(A P W V D E:Coeff)(p q K boxp boxq:ℂ)
 (hd:∀J:Slot,J.card=3→D J=Complex.I*((-3/L:ℝ):ℂ)*star2 L W J)
 (he:∀J:Slot,J.card=3→E J=Complex.I*((-3/L:ℝ):ℂ)*star2 L V J)
 (Kread:pairS 1 2 W V=K)(hp:boxp= -3*p/(L:ℂ)^2)(hq:boxq= -3*q/(L:ℂ)^2):
 waveLift L K p q boxp boxq (pairA 1 1 A P)+Complex.I*rawMixed L A P W V D E p q/12=0:=by
 unfold waveLift rawMixed
 rw [actual_cross L lp A P W V D E p q K hd he Kread,hp,hq]
 ring
#print axioms actual_same_curl
#print axioms actual_pair_radius
#print axioms actual_cross
#print axioms actual_nonlinear_cancellation
end AdS5CFT4.Moduli.ChiralTauQuadraticEquation
