import AdS5CFT4.Protected.MixedExchangeFourDensity
import AdS5CFT4.Protected.ProjectiveFourD

/-! Literal Schwinger parameters for the mixed exchange shifted
weights (2,1,p,p−1), including absolute Fubini. The genuine R4
Gaussian and radial height moment Γ(p−1) give a different overall
normalization from an equal-weight contact. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact Four

def jointM(p:ℝ)(a b c e:E4)(P:Point 4)(t:Params):ℝ:=
 P.1^(2*p-3)*(Four.aux 2 (den P a) t.1.1*Four.aux 1 (den P b) t.1.2)*(Four.aux p (den P c) t.2.1*Four.aux (p-1) (den P e) t.2.2)
-- `aux` is the Schwinger integrand of Four; qualify explicitly to
-- distinguish it from the auxiliary dimension in the Newton lift.

def gammaNorm(p:ℝ):ℝ:=Gamma p*Gamma (p-1)
lemma gammaNorm_pos{p:ℝ}(hp:1<p):0<gammaNorm p:=mul_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by linarith))
lemma leg_parameter(d:ℝ){P:Point 4}(hz:0<P.1)(a:E4):Kraw d P.1 P.2 a=P.1^d*(den P a)^(-d):=by
 rw [Kraw,den,add_comm (P.1^2),div_rpow hz.le (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv]
lemma joint_bulk{p:ℝ}(hp:1<p)(a b c e:E4){P:Point 4}(hz:0<P.1):
 (∫t,jointM p a b c e P t ∂rays)=gammaNorm p*shiftedDensity p a b c e P:=by
 have hh(u:E4):0<den P u:=by unfold den;positivity
 unfold jointM
 -- factor the four independent positive Schwinger variables
 have E(t:Params):P.1^(2*p-3)*(Four.aux 2 (den P a) t.1.1*Four.aux 1 (den P b) t.1.2)*
   (Four.aux p (den P c) t.2.1*Four.aux (p-1) (den P e) t.2.2)=
   P.1^(2*p-3)*((fun t:Pair=>Four.aux 2 (den P a) t.1*Four.aux 1 (den P b) t.2) t.1*
   (fun t:Pair=>Four.aux p (den P c) t.1*Four.aux (p-1) (den P e) t.2) t.2):=by ring
 simp_rw [E]
 rw [integral_const_mul,integral_prod_mul (fun t:Pair=>Four.aux 2 (den P a) t.1*Four.aux 1 (den P b) t.2)
  (fun t:Pair=>Four.aux p (den P c) t.1*Four.aux (p-1) (den P e) t.2),integral_prod_mul,integral_prod_mul,
  aux_int (by norm_num) (hh a),aux_int (by norm_num) (hh b),aux_int (by linarith) (hh c),aux_int (by linarith) (hh e)]
 unfold shiftedDensity gammaNorm
 rw [leg_parameter _ hz a,leg_parameter _ hz b,leg_parameter _ hz c,leg_parameter _ hz e]
 rw [show Gamma (2:ℝ)=1 by simp,Gamma_one,mul_one,mul_one]
 have R:P.1^(-(5:ℝ))*P.1^(2:ℝ)*P.1^(1:ℝ)*P.1^p*P.1^(p-1)=P.1^(2*p-3):=by
  rw [←rpow_add hz,←rpow_add hz,←rpow_add hz,←rpow_add hz];congr 1;ring
 rw [←R];ring

theorem actual_joint_L1{p:ℝ}(hp:1<p){a b c e:E4}(h:separated a b c e):
 Integrable (Function.uncurry (jointM p a b c e)) ((halfSpace 4).prod rays):=by
 apply positive_fubini
 · unfold Function.uncurry jointM Four.aux den;fun_prop
 · filter_upwards [Four.Derivative.positive_height] with P hz
   filter_upwards [rays_active] with t ht
   obtain ⟨h1,h2,h3,h4⟩:=ht;unfold jointM Four.aux;positivity
 · filter_upwards [Four.Derivative.positive_height] with P hz
   rw [joint_bulk hp a b c e hz];exact mul_pos (gammaNorm_pos hp) (shifted_density_pos p a b c e hz)
 · have E:(∫P,∫t,jointM p a b c e P t ∂rays ∂halfSpace 4)=gammaNorm p*∫P,shiftedDensity p a b c e P ∂halfSpace 4:=by
    rw [←integral_const_mul];exact integral_congr_ae (Four.Derivative.positive_height.mono (fun _ hz=>joint_bulk hp a b c e hz))
   rw [E];exact mul_pos (gammaNorm_pos hp) (shifted_density_integral_pos hp h)

def lengthsM(p:ℝ)(t:Params):ℝ:=t.1.1*t.2.1^(p-1)*t.2.2^(p-2)
def radialM(p s z:ℝ):ℝ:=z^(2*p-3)*exp (-s*z^2)
def schM(p:ℝ)(a b c e:E4)(t:Params):ℝ:=lengthsM p t*(T t)^(-(p+1))*exp (-(pairsQ t a b c e/T t))
lemma radialM_int {p s:ℝ}(hp:1<p)(hs:0<s):(∫z,radialM p s z ∂rayMeasure)=Gamma (p-1)/2*s^(-(p-1)):=by
 have H:=radialS_int (d:=(p+1)/2) (by linarith) hs
 unfold radialS at H
 rw [show 4*((p+1)/2)-5=2*p-3 by ring,show 2*((p+1)/2)-2=p-1 by ring] at H
 exact H.trans (by ring)
lemma joint_params{p:ℝ}(hp:1<p)(a b c e:E4){t:Params}(ht:active t):
 (∫P,jointM p a b c e P t ∂halfSpace 4)=π^2/2*Gamma (p-1)*schM p a b c e t:=by
 let L:=lengthsM p t*exp (-(pairsQ t a b c e/T t))
 have EQ(P:Point 4):jointM p a b c e P t=L*(radialM p (T t) P.1*flatS (T t) (bary t a b c e) P.2):=by
  have X:=variance t ht P.2 a b c e;rw [dist_eq_norm P.2 (bary t a b c e)] at X
  have Y:-(den P a*t.1.1)+ -(den P b*t.1.2)+ -(den P c*t.2.1)+ -(den P e*t.2.2)=
    -(pairsQ t a b c e/T t)+ -(T t)*P.1^2+ -(T t)*‖P.2-bary t a b c e‖^2:=by
    unfold den;change _=_+ -(t.1.1+t.1.2+t.2.1+t.2.2)*P.1^2+_;linarith only [X]
  have E:=congrArg Real.exp Y;simp only [exp_add,neg_mul] at E
  unfold jointM Four.aux L lengthsM radialM flatS
  norm_num [show p-1-1=p-2 by ring]
  linear_combination P.1^(2*p-3)*t.1.1*t.2.1^(p-1)*t.2.2^(p-2)*E
 simp_rw [EQ]
 rw [integral_const_mul,integral_prod_mul (radialM p _) (flatS _ _),radialM_int hp (T_pos ht),flatS_int (T_pos ht)]
 unfold schM L
 have R:(T t)^(-(p-1))*(T t)^(-(2:ℝ))=(T t)^(-(p+1)):=by rw [←rpow_add (T_pos ht)];congr 1;ring
 rw [←R,rpow_neg (T_pos ht).le (2:ℝ),rpow_two]
 ring

theorem actual_shifted_schwinger{p:ℝ}(hp:1<p){a b c e:E4}(h:separated a b c e):
 (∫P,shiftedDensity p a b c e P ∂halfSpace 4)=π^2/(2*Gamma p)*∫t,schM p a b c e t ∂rays:=by
 have J:=integral_integral_swap (actual_joint_L1 hp h)
 rw [integral_congr_ae (Four.Derivative.positive_height.mono (fun _ hz=>joint_bulk hp a b c e hz)),
    integral_congr_ae (rays_active.mono (fun _ ht=>joint_params hp a b c e ht)),integral_const_mul,integral_const_mul] at J
 unfold gammaNorm at J
 have Q:Gamma p≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have P:Gamma (p-1)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have E:Gamma p*(∫P,shiftedDensity p a b c e P ∂halfSpace 4)=π^2/2*(∫t,schM p a b c e t ∂rays):=by
  apply mul_left_cancel₀ P;linear_combination J
 field_simp [Q];linear_combination 2*E
lemma shifted_schwinger_L1{p:ℝ}(hp:1<p){a b c e:E4}(h:separated a b c e):Integrable (schM p a b c e) rays:=by
 apply Integrable.of_integral_ne_zero
 intro H;have J:=actual_shifted_schwinger hp h;rw [H,mul_zero] at J
 exact (shifted_density_integral_pos hp h).ne' J
#print axioms actual_joint_L1
#print axioms actual_shifted_schwinger
end AdS5CFT4.Protected.Witten.MixedExchange
