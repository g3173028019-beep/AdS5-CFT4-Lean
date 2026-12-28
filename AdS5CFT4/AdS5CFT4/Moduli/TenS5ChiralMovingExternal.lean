import AdS5CFT4.Moduli.TenS5ChiralMovingWedgeJet
import AdS5CFT4.Moduli.TenS5ChiralZeroJetHodge
noncomputable section
namespace AdS5CFT4.Moduli.ChiralZeroJetHodge
open ChiralUniversalMixedHodge ChiralStaticHodge
lemma actual_star2_linear(b c:ℝ)(R E:Two)(i j k:E5):star2 (fun a d=>b*R a d+c*E a d) i j k=b*star2 R i j k+c*star2 E i j k:=by norm_num [star2,ps] <;>ring
/-- Genuine χ' and χ mixed Hodge velocity, with actual complementary
chiral and contraction-star signs from previous zero-jet identity. -/
theorem actual_moving_hodge(s v:E5→ℝ)(q b c:ℝ)(A B:Three)(Ra Rb:Two)(hs:tr5 s= -q)
 (hA:∀i j k,star2 Rb i j k= -A i j k)(hB:∀i j k,star2 Ra i j k=B i j k)
 (IA:∀i j k,star2 (interior v A) i j k= -wedge1 v Rb i j k)(IB:∀i j k,star2 (interior v B) i j k=wedge1 v Ra i j k)(i j k:E5):
 star2 (fun a d=>b*Ra a d+c*accel s v q A Ra a d) i j k=b*B i j k+c*(rho3 s B i j k-wedge1 v Rb i j k)∧
 -star2 (fun a d=>b*Rb a d+c*accel s v q B Rb a d) i j k=b*A i j k+c*(rho3 s A i j k-wedge1 v Ra i j k):=by
 obtain ⟨HA,HB⟩:=actual_accel_hodge s v q A B Ra Rb hs hA hB IA IB i j k
 constructor
 · rw [actual_star2_linear,hB,HA]
 · rw [actual_star2_linear,hA];linear_combination c*HB
#print axioms actual_moving_hodge
end AdS5CFT4.Moduli.ChiralZeroJetHodge
namespace AdS5CFT4.Moduli.ChiralMoving
open Finset ChiralTTGeometry ChiralStaticAmbient
open ChiralZeroJetAcceleration (clock actual_clockJet)
open scoped BigOperators
def chiPath(c b m x:ℝ):ℝ:=c+b*x+m*clock x
def chiPrime(b m x:ℝ):ℝ:=b+m*x
lemma actual_chiJet(c b m:ℝ):HasDerivAt (chiPath c b m) b 0:=by
 unfold chiPath;apply (((hasDerivAt_const (0:ℝ) c).fun_add ((hasDerivAt_id' (0:ℝ)).const_mul b)).fun_add ((actual_clockJet 0).const_mul m)).congr_deriv;ring
lemma actual_chiPrimeJet(b m:ℝ):HasDerivAt (chiPrime b m) m 0:=by unfold chiPrime;apply (((hasDerivAt_id' (0:ℝ)).const_mul m).const_add b).congr_deriv;ring
lemma actual_weightJet(s p:Vec)(i j k:Axis):HasDerivAt (fun x=>weight (flowVel s p x) i j k) (weight p i j k) 0:=by
 unfold weight;exact (((actual_velJet s p 0 i).fun_add (actual_velJet s p 0 j)).fun_add (actual_velJet s p 0 k))
def Bpath(z0 s p:Vec)(F:Three)(c b m x:ℝ)(i j k:Axis):ℝ:=(chiPrime b m x+chiPath c b m x*weight (flowVel s p x) i j k)*F i j k-2*(chiPath c b m x*flowWTime z0 s p F x i j k)
def Bzero(z0 s:Vec)(F:Three)(c b:ℝ)(i j k:Axis):ℝ:=(b+c*weight s i j k)*F i j k-2*c*wedgeAt z0 s F i j k
def Bprime(z0 s p:Vec)(F:Three)(c b m:ℝ)(i j k:Axis):ℝ:=(m+b*weight s i j k+c*weight p i j k)*F i j k-2*b*wedgeAt z0 s F i j k-2*c*wPrime z0 s p F i j k
lemma actual_B0(z0 s p:Vec)(F:Three)(c b m:ℝ)(i j k:Axis):Bpath z0 s p F c b m 0 i j k=Bzero z0 s F c b i j k:=by
 simp [Bpath,Bzero,chiPath,chiPrime,clock,flowVel,weight,actual_W0] <;>ring
lemma actual_BJet(z0 s p:Vec)(F:Three)(c b m:ℝ)(i j k:Axis)(hp:normZ z0≠0):HasDerivAt (fun x=>Bpath z0 s p F c b m x i j k) (Bprime z0 s p F c b m i j k) 0:=by
 unfold Bpath
 apply ((((actual_chiPrimeJet b m).fun_add ((actual_chiJet c b m).fun_mul (actual_weightJet s p i j k))).mul_const (F i j k)).fun_sub (((actual_chiJet c b m).fun_mul (actual_WTimeJet z0 s p F i j k hp)).const_mul 2)).congr_deriv
 simp [Bprime,chiPath,clock,flowVel,weight,actual_W0] <;>ring
/-- Actual angular Hodge current at all x in fixed-y/coframe chart. -/
lemma actual_B_read(d s p y:Vec)(dn:∀i,d i≠0)(F:Three)(c b m x:ℝ)(i j k:Axis):flowB (flowT d s p x) (flowVel s p x) F (chiPath c b m x) (chiPrime b m x) (flowU d s p y x) i j k=Bpath (fun a=>d a*y a) s p F c b m x i j k:=by
 unfold flowB Bpath;rw [actual_W_read d s p y dn F x i j k];ring
lemma actual_weight_lin(p s:Vec)(h:ℝ)(i j k:Axis):weight (p+h•s) i j k=weight p i j k+h*weight s i j k:=by unfold weight;simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
lemma actual_W_lin(z0 p s:Vec)(F:Three)(h:ℝ)(i j k:Axis):wedgeAt z0 (p+h•s) F i j k=wedgeAt z0 p F i j k+h*wedgeAt z0 s F i j k:=by unfold wedgeAt wedge applyStrain;simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>ring
/-- True original external d*G3 row at selected spacelike varying
diagonal scalar background. Source term is i F5_41∧G12 with
coefficient −2(b W_s+c EPair), since dx crosses one internal
slot after *dx. J'/J=h gives external density friction. -/
theorem actual_external_cancel(d z0 s p:Vec)(dn:∀i,d i≠0)(F:Three)(c b m h:ℝ)(i j k:Axis)(hp:normZ z0≠0)(J:ℝ→ℝ)(Jn:J 0≠0)(hJ:HasDerivAt J (h*J 0) 0):
 (den30 d i j k/J 0)*deriv (fun x=>J x*Bpath z0 s p F c b m x i j k/den3 d s p x i j k) 0+2*(b*wedgeAt z0 s F i j k+c*EPair z0 s F i j k)=
 (m+h*b+c*(weight (p+h•s) i j k-(weight s i j k)^2))*F i j k-2*c*wedgeAt z0 (p+h•s) F i j k:=by
 rw [actual_weighted_derivative d s p dn i j k J (fun x=>Bpath z0 s p F c b m x i j k) h (Bprime z0 s p F c b m i j k) Jn hJ (actual_BJet z0 s p F c b m i j k hp),actual_B0]
 have H:=actual_Wcov z0 s p F i j k hp
 rw [(actual_WTimeJet z0 s p F i j k hp).deriv,actual_W0] at H
 unfold Bprime Bzero;rw [actual_weight_lin,actual_W_lin]
 linear_combination -2*c*H
#print axioms actual_BJet
#print axioms actual_B_read
#print axioms actual_external_cancel
end AdS5CFT4.Moduli.ChiralMoving
