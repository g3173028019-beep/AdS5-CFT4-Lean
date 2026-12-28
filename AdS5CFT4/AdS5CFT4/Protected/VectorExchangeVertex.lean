import AdS5CFT4.Protected.VectorExchangeBoundary
import AdS5CFT4.Protected.BFExchangeSchwinger
/-! # Pairing the physical Maxwell solution against the second scalar current
Contract all five actual frame components. The result is an alternating sum
of four positive, integrable higher-leg scalar diagrams. In the internal
parameter order (a,b,c,e) the source pairs are ac and be. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real MeasureTheory Set Filter Contact Four BFExchange
def choice {α:Type*} (h:Bool) (a b:α):=if h then a else b
def term (h l:Bool) (a b c e:E4) (P:Point 4):=
  Derivative.eta (choice h a c) (choice l b e) P*exchangeDensity a b c e P
def alt (f:Bool→Bool→ℝ):= f true true-f true false-f false true+f false false
def vectorDensity (a b c e:E4) (X:Point 4):=X.1^(-(5:ℝ))*
  inner5 (current (coord 0 a) (coord 0 c) (coord X.1 X.2))
    (potential (coord 0 b) (coord 0 e) (coord X.1 X.2))
def vectorDiagram (a b c e:E4):=∫ X,vectorDensity a b c e X ∂halfSpace 4

private lemma contract {p a b c e:P} (h:0<p 0) (ha:a 0=0) (hb:b 0=0) (hc:c 0=0) (he:e 0=0) :
    inner5 (current a c p) (potential b e p)=
     -((K p a*K p c)^2*(K p b*K p e)/Q b e)*(Q a b*K p a*K p b-Q a e*K p a*K p e-
       Q c b*K p c*K p b+Q c e*K p c*K p e):=by
  have one (i:I):current a c p i*potential b e p i=
      ((K p a*K p c)^2*(K p b*K p e)/(2*Q b e))*
       ((v p a i*v p b i-v p a i*v p e i)-(v p c i*v p b i-v p c i*v p e i)):=by
    rw [current_evaluated h ha hc];unfold potential grad;ring
  unfold inner5;simp_rw [one,←Finset.mul_sum,Finset.sum_sub_distrib]
  change _*((inner5 (v p a) (v p b)-inner5 (v p a) (v p e))-
    (inner5 (v p c) (v p b)-inner5 (v p c) (v p e)))=_
  rw [gradient_dot h ha hb,gradient_dot h ha he,gradient_dot h hc hb,gradient_dot h hc he];ring

lemma vertex_terms (a b c e:E4) {X:Point 4} (h:0<X.1):vectorDensity a b c e X=
    - (dist b e^2)⁻¹*alt (fun j k=>term j k a b c e X) := by
  unfold vectorDensity;rw [contract h (coord0 0 a) (coord0 0 b) (coord0 0 c) (coord0 0 e)]
  have k (u:E4):Kraw 2 X.1 X.2 u=Kraw 1 X.1 X.2 u^2:=by simp [Kraw,rpow_two]
  unfold alt term choice Derivative.eta;dsimp only
  simp only [Bool.false_eq_true,ite_false,ite_true,scalar_leg,qcoord,sub_zero,zero_pow (by decide:(2:ℕ)≠0),zero_add,dist_comm c b]
  unfold exchangeDensity;rw [k,k];simp only [Kraw,rpow_one,den,add_comm (X.1^2)];ring

theorem termL1 (H L:Bool) {a b c e:E4} (h:separated a b c e):
    Integrable (term H L a b c e) (halfSpace 4):=by
  apply (densityL1 h).mono' (by unfold term Derivative.eta exchangeDensity den Kraw;fun_prop)
  filter_upwards [Derivative.positive_height] with X hz
  have pos:0≤exchangeDensity a b c e X:=by unfold exchangeDensity Kraw;positivity
  rw [term,Real.norm_of_nonneg (mul_nonneg (by unfold Derivative.eta den;positivity) pos)]
  exact (mul_le_mul_of_nonneg_right (Derivative.eta_le _ _ hz) pos).trans_eq (one_mul _)

theorem genuine_reduction {a b c e:E4} (h:separated a b c e):
    vectorDiagram a b c e= -(dist b e^2)⁻¹*alt (fun j k=>∫ X,term j k a b c e X ∂halfSpace 4):=by
  rw [vectorDiagram,integral_congr_ae (Derivative.positive_height.mono (fun _ hz=>vertex_terms a b c e hz)),integral_const_mul]
  unfold alt
  have L:=integral_add (((termL1 true true h).sub (termL1 true false h)).sub (termL1 false true h)) (termL1 false false h)
  have J:=integral_sub ((termL1 true true h).sub (termL1 true false h)) (termL1 false true h)
  have K:=integral_sub (termL1 true true h) (termL1 true false h)
  simp only [Pi.add_apply,Pi.sub_apply] at L J K;dsimp only;rw [L,J,K]

end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.genuine_reduction
