import AdS5CFT4.Protected.GravitonStressVertex
import AdS5CFT4.Protected.VectorExchangeVertex
/-! # Four genuine external BF scalars in the full tensor exchange
Every term is a distance polynomial times a finite higher contact diagram;
the sign cancellations are applied only after establishing separate L¹
control. The internal leg is the explicit solution of the full Einstein
system, not an inferred Mellin pole. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Set Filter MeasureTheory Contact Four BFExchange VectorExchange
def twoMark (a b c e i j k l:E4) (P:Point 4):=
  Derivative.eta i j P*Derivative.eta k l P*exchangeDensity a b c e P
def five (x y w r q:ℝ):=x-y-w+r+q
def combination (a b c e:E4) (L:(E4→E4→E4→E4→ℝ)):=five (L e a e c) (L e a b c) (L b a e c) (L b a b c) (L b e a c)
def genuineDensity (a b c e:E4) (X:Point 4):=X.1^(-(5:ℝ))*
  vtx (coord 0 a) (coord 0 b) (coord 0 c) (coord 0 e) (coord X.1 X.2)
def exchange (a b c e:E4):=∫ X,genuineDensity a b c e X ∂halfSpace 4
lemma markLeg (z:ℝ) (u a b:E4):mark (coord 0 a) (coord 0 b) (coord z u)=Derivative.eta a b (z,u):=by
  unfold mark S Derivative.eta VectorExchange.K den;simp only [qcoord,coord0,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add];ring
lemma measureLeg {z:ℝ} (hz:0<z) (u a b c e:E4):
    z^(-(5:ℝ))*((S (coord 0 a) (coord 0 c) (coord z u))^2*S (coord 0 b) (coord 0 e) (coord z u))=
    exchangeDensity a b c e (z,u):=by
  have k (x:E4):Kraw 2 z u x=(Kraw 1 z u x)^2:=by rw [Kraw,Kraw,rpow_one,show (2:ℝ)=(2:ℕ) from rfl,rpow_natCast]
  simp only [S,scalar_leg,exchangeDensity];rw [k,k];ring
lemma genuine_terms {P:Point 4} (hz:0<P.1) (a b c e:E4):
    genuineDensity a b c e P= -32/(3*dist b e^2)*combination a b c e (fun i j k l=>twoMark a b c e i j k l P):=by
  unfold genuineDensity;rw [actual_second_vertex (p:=coord P.1 P.2) hz rfl rfl rfl rfl]
  simp only [qcoord,sub_self,zero_pow (by decide:(2:ℕ)≠0),zero_add,markLeg]
  unfold combination five twoMark
  rw [←measureLeg hz];ring
lemma term_L1 {a b c e:E4} (h:separated a b c e) (i j k l:E4):
    Integrable (twoMark a b c e i j k l) (halfSpace 4):=by
  apply (densityL1 h).mono' (by unfold twoMark Derivative.eta exchangeDensity den Kraw;fun_prop)
  filter_upwards [Derivative.positive_height] with X hz
  have P:0≤exchangeDensity a b c e X:=by unfold exchangeDensity Kraw;positivity
  have e (i j:E4):0≤Derivative.eta i j X:=by unfold Derivative.eta den;positivity
  have E:=mul_le_mul (Derivative.eta_le i j hz) (Derivative.eta_le k l hz) (e k l) (by positivity : (0:ℝ)≤1)
  unfold twoMark;rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (e i j) (e k l)) P)]
  calc _≤(1*1)*_:=mul_le_mul_of_nonneg_right E P
       _=_:=by ring
theorem finite_exchange {a b c e:E4} (h:separated a b c e):Integrable (genuineDensity a b c e) (halfSpace 4):=by
  have I:Integrable (fun P=>combination a b c e (fun i j k l=>twoMark a b c e i j k l P)) (halfSpace 4):=
    (((((term_L1 h e a e c).sub (term_L1 h e a b c)).sub (term_L1 h b a e c)).add (term_L1 h b a b c)).add (term_L1 h b e a c))
  exact (I.const_mul (-32/(3*dist b e^2))).congr (Derivative.positive_height.mono (fun X hz=>(genuine_terms hz a b c e).symm))
theorem genuine_four {a b c e:E4} (h:separated a b c e):
    exchange a b c e= -32/(3*dist b e^2)*combination a b c e
      (fun i j k l=>∫ X,twoMark a b c e i j k l X ∂halfSpace 4):=by
  unfold exchange;rw [integral_congr_ae (Derivative.positive_height.mono (fun X hz=>genuine_terms hz a b c e)),integral_const_mul]
  unfold combination five
  let A:=term_L1 h e a e c;let B:=term_L1 h e a b c;let C:=term_L1 h b a e c;let D:=term_L1 h b a b c;let E:=term_L1 h b e a c
  have P:=integral_sub A B;have Q:=integral_sub (A.sub B) C;have R:=integral_add ((A.sub B).sub C) D;have S:=integral_add (((A.sub B).sub C).add D) E
  simp only [Pi.add_apply,Pi.sub_apply] at P Q R S;rw [S,R,Q,P]
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.genuine_four
#print axioms AdS5CFT4.Protected.Witten.Graviton.finite_exchange
