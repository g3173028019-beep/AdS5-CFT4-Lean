import AdS5CFT4.Protected.MixedEqualPairSpinVertices
import AdS5CFT4.Protected.MixedBFEqualPairChannel

/-! Physical AdS invariant-volume multiplication for both massless
equal-pair exchange contractions. Every listed marked density is
absolutely L1 because the genuine D_{11pp} is, and η≤1. The additional
Einstein off-shell single mark is retained and vanishes only at p=2. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Graviton.EqualPair (trueTensor trueVector)
open AdS5CFT4.Protected.Witten.Graviton.MixedTensor (pval)
open AdS5CFT4.Protected.Witten.VectorExchange (coord coord0 qcoord scalar_leg)

def wN(n:ℕ):Weights:=lowered (pval n) (by unfold pval;linarith [Nat.cast_nonneg (α:=ℝ) n])
def vectorDensity(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*trueVector n (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)
def tensorDensity(n:ℕ)(a b c e:E4)(X:Point 4):ℝ:=X.1^(-(5:ℝ))*trueTensor n (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)
lemma original_base(n:ℕ)(a b c e:E4)(X:Point 4):
 X.1^(-(5:ℝ))*
 (AdS5CFT4.Protected.Witten.Graviton.S (coord 0 a) (coord 0 b) (coord X.1 X.2)*
 AdS5CFT4.Protected.Witten.Graviton.EqualPair.pairP n (coord 0 c) (coord 0 e) (coord X.1 X.2))=
 density (wN n) a b c e X:=by
 unfold Witten.Graviton.S Witten.Graviton.EqualPair.pairP density wN lowered
 simp only [scalar_leg,pval,rpow_one]
 have E(x:E4):Kraw 1 X.1 X.2 x^(n+2)=Kraw ((n:ℝ)+2) X.1 X.2 x:=by
  unfold Kraw;rw [rpow_one,←rpow_natCast];push_cast;rfl
 rw [E,E];ring
lemma mark_read(i:Edge)(a b c e:E4)(X:Point 4):
 Witten.Graviton.mark (coord 0 (pointPair i a b c e).1) (coord 0 (pointPair i a b c e).2) (coord X.1 X.2)=markFactor i a b c e X:=by
 unfold Witten.Graviton.mark Witten.Graviton.S markFactor Derivative.eta Witten.VectorExchange.K den
 simp only [qcoord,coord0,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add];ring
theorem vector_actual(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 vectorDensity n a b c e X= -pval n/(2*dist a b^2)*
 (markedDensity (wN n) .ac a b c e X-markedDensity (wN n) .ae a b c e X-markedDensity (wN n) .bc a b c e X+markedDensity (wN n) .be a b c e X):=by
 unfold vectorDensity
 rw [Witten.Graviton.EqualPair.actual_vector_contraction n hz (coord0 0 a) (coord0 0 b) (coord0 0 c) (coord0 0 e)]
 have E(i:Edge):Witten.Graviton.mark (coord 0 (pointPair i a b c e).1) (coord 0 (pointPair i a b c e).2) (coord X.1 X.2)=markFactor i a b c e X:=mark_read i a b c e X
 have A:=E .ac;have B:=E .ae;have C:=E .bc;have D:=E .be
 simp only [pointPair] at A B C D
 rw [A,B,C,D,qcoord]
 simp only [sub_self,zero_pow (by decide:(2:ℕ)≠0),zero_add]
 unfold markedDensity;rw [←original_base];ring

theorem tensor_actual(n:ℕ)(a b c e:E4){X:Point 4}(hz:0<X.1):
 tensorDensity n a b c e X= -8*(pval n)^2/(3*dist a b^2)*
 (doubleDensity (wN n) .bc .be a b c e X-doubleDensity (wN n) .bc .ae a b c e X-doubleDensity (wN n) .ac .be a b c e X+
 doubleDensity (wN n) .ac .ae a b c e X+doubleDensity (wN n) .ab .ce a b c e X)+
 (8*pval n*(pval n-2)/(3*dist a b^2))*markedDensity (wN n) .ab a b c e X:=by
 unfold tensorDensity
 rw [Witten.Graviton.EqualPair.actual_tensor_contraction n hz (coord0 0 a) (coord0 0 b) (coord0 0 c) (coord0 0 e)]
 have A:=mark_read .ac a b c e X;have B:=mark_read .ae a b c e X;have C:=mark_read .bc a b c e X;have D:=mark_read .be a b c e X
 have E:=mark_read .ab a b c e X;have F:=mark_read .ce a b c e X
 simp only [pointPair] at A B C D E F
 rw [A,B,C,D,E,F,qcoord]
 simp only [sub_self,zero_pow (by decide:(2:ℕ)≠0),zero_add]
 unfold markedDensity doubleDensity;rw [←original_base];ring

theorem double_L1(w:Weights)(i j:Edge)(a b c e:E4)(h:Integrable (density w a b c e) (halfSpace 4)):
 Integrable (doubleDensity w i j a b c e) (halfSpace 4):=by
 have E:=actual_mark_L1 w j a b c e h
 apply E.mono' (by unfold doubleDensity markFactor Derivative.eta density den Kraw;fun_prop)
 filter_upwards [Derivative.positive_height] with X hz
 unfold doubleDensity markedDensity
 rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (markFactor_nonneg i a b c e X hz) (markFactor_nonneg j a b c e X hz)) (density_pos w a b c e hz).le)]
 calc _=markFactor i a b c e X*(markFactor j a b c e X*density w a b c e X):=by ring
      _≤_:=mul_le_of_le_one_left (mul_nonneg (markFactor_nonneg j a b c e X hz) (density_pos w a b c e hz).le) (markFactor_le i a b c e hz)
#print axioms vector_actual
#print axioms tensor_actual
#print axioms double_L1
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
