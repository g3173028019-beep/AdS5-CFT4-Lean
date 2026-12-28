import AdS5CFT4.Protected.UnequalFourWeights
import AdS5CFT4.Protected.MixedExchangeSchwinger
import AdS5CFT4.Protected.ProjectiveFourD

/-! General unequal positive external weights in the actual
real Schwinger transform. L1 source input, positive parameter
factorization, and original 4d Gaussian and radial Γ moment. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open Real MeasureTheory Set Filter

def pairA(u v A B:ℝ)(t:Pair):ℝ:=aux u A t.1*aux v B t.2
def joint(w:Weights)(a b c e:E4)(P:Point 4)(t:Params):ℝ:=
 P.1^(2*w.D-5)*(pairA w.a w.b (den P a) (den P b) t.1*pairA w.c w.e (den P c) (den P e) t.2)
lemma pairA_int{u v A B:ℝ}(hu:0<u)(hv:0<v)(hA:0<A)(hB:0<B):(∫t,pairA u v A B t ∂pairs)=(A^(-u)*Gamma u)*(B^(-v)*Gamma v):=by
 unfold pairA;rw [integral_prod_mul,aux_int hu hA,aux_int hv hB]
lemma actual_joint_bulk(w:Weights)(a b c e:E4){P:Point 4}(hz:0<P.1):
 (∫t,joint w a b c e P t ∂rays)=w.gammaNorm*density w a b c e P:=by
 have hh(x:E4):0<den P x:=by unfold den;positivity
 unfold joint
 rw [integral_const_mul,integral_prod_mul (pairA _ _ _ _) (pairA _ _ _ _),pairA_int w.ha w.hb (hh a) (hh b),pairA_int w.hc w.he (hh c) (hh e)]
 rw [density,AdS5CFT4.Protected.Witten.MixedExchange.leg_parameter _ hz a,
  AdS5CFT4.Protected.Witten.MixedExchange.leg_parameter _ hz b,
  AdS5CFT4.Protected.Witten.MixedExchange.leg_parameter _ hz c,
  AdS5CFT4.Protected.Witten.MixedExchange.leg_parameter _ hz e]
 have R:P.1^(-(5:ℝ))*P.1^w.a*P.1^w.b*P.1^w.c*P.1^w.e=P.1^(2*w.D-5):=by rw [←rpow_add hz,←rpow_add hz,←rpow_add hz,←rpow_add hz];congr 1;unfold Weights.D;ring
 rw [←R];unfold Weights.gammaNorm;ring

theorem actual_joint_L1(w:Weights)(a b c e:E4)(h:Integrable (density w a b c e) (halfSpace 4)):
 Integrable (Function.uncurry (joint w a b c e)) ((halfSpace 4).prod rays):=by
 apply positive_fubini
 · unfold Function.uncurry joint pairA aux den;fun_prop
 · filter_upwards [Derivative.positive_height] with P hz
   filter_upwards [rays_active] with t ht
   obtain ⟨h1,h2,h3,h4⟩:=ht;unfold joint pairA aux;positivity
 · filter_upwards [Derivative.positive_height] with P hz
   rw [actual_joint_bulk w a b c e hz];exact mul_pos w.gammaNorm_pos (density_pos w a b c e hz)
 · have EQ:(∫P,∫t,joint w a b c e P t ∂rays ∂halfSpace 4)=w.gammaNorm*Dfun w a b c e:=by
    unfold Dfun;rw [←integral_const_mul];exact integral_congr_ae (Derivative.positive_height.mono fun _ hz=>actual_joint_bulk w a b c e hz)
   rw [EQ];exact mul_pos w.gammaNorm_pos (Dfun_pos w a b c e h)

def lengths(w:Weights)(t:Params):ℝ:=t.1.1^(w.a-1)*t.1.2^(w.b-1)*t.2.1^(w.c-1)*t.2.2^(w.e-1)
def sch(w:Weights)(a b c e:E4)(t:Params):ℝ:=lengths w t*(T t)^(-w.D)*exp (-(pairsQ t a b c e/T t))
lemma actual_joint_parameters(w:Weights)(a b c e:E4){t:Params}(ht:active t):
 (∫P,joint w a b c e P t ∂halfSpace 4)=π^2/2*Gamma (w.D-2)*sch w a b c e t:=by
 let L:=lengths w t*exp (-(pairsQ t a b c e/T t))
 have EQ(P:Point 4):joint w a b c e P t=L*(radialS (w.D/2) (T t) P.1*flatS (T t) (bary t a b c e) P.2):=by
  have X:=variance t ht P.2 a b c e;rw [dist_eq_norm P.2 (bary t a b c e)] at X
  have Y:-(den P a*t.1.1)+ -(den P b*t.1.2)+ -(den P c*t.2.1)+ -(den P e*t.2.2)=
    -(pairsQ t a b c e/T t)+ -(T t)*P.1^2+ -(T t)*‖P.2-bary t a b c e‖^2:=by
    unfold den;change _=_+ -(t.1.1+t.1.2+t.2.1+t.2.2)*P.1^2+_;linarith only [X]
  have E:=congrArg Real.exp Y;simp only [exp_add,neg_mul] at E
  unfold joint pairA aux L lengths radialS flatS
  rw [show 4*(w.D/2)-5=2*w.D-5 by ring]
  simp only [neg_mul]
  linear_combination P.1^(2*w.D-5)*t.1.1^(w.a-1)*t.1.2^(w.b-1)*t.2.1^(w.c-1)*t.2.2^(w.e-1)*E
 simp_rw [EQ]
 rw [integral_const_mul,integral_prod_mul (radialS _ _) (flatS _ _),radialS_int (by linarith [w.hD]) (T_pos ht),flatS_int (T_pos ht),show 2*(w.D/2)-2=w.D-2 by ring]
 unfold sch L
 have R:(T t)^(-(w.D-2))*(T t)^(-(2:ℝ))=(T t)^(-w.D):=by rw [←rpow_add (T_pos ht)];congr 1;ring
 rw [←R,rpow_neg (T_pos ht).le (2:ℝ),rpow_two];ring

theorem actual_unequal_schwinger(w:Weights)(a b c e:E4)(h:Integrable (density w a b c e) (halfSpace 4)):
 Dfun w a b c e=π^2*Gamma (w.D-2)/(2*w.gammaNorm)*(∫t,sch w a b c e t ∂rays):=by
 have H:=integral_integral_swap (actual_joint_L1 w a b c e h)
 rw [integral_congr_ae (Derivative.positive_height.mono fun _ hz=>actual_joint_bulk w a b c e hz),
    integral_congr_ae (rays_active.mono fun _ ht=>actual_joint_parameters w a b c e ht),integral_const_mul,integral_const_mul] at H
 unfold Dfun;field_simp [w.gammaNorm_pos.ne'];linear_combination 2*H
lemma actual_unequal_schwinger_L1(w:Weights)(a b c e:E4)(h:Integrable (density w a b c e) (halfSpace 4)):
 Integrable (sch w a b c e) rays:=by
 apply Integrable.of_integral_ne_zero
 intro E;have H:=actual_unequal_schwinger w a b c e h;rw [E,mul_zero] at H
 exact (Dfun_pos w a b c e h).ne' H
#print axioms actual_unequal_schwinger
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal
