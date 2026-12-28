import AdS5CFT4.Moduli.TenS5ChiralMovingCoframe
noncomputable section
namespace AdS5CFT4.Moduli.ChiralMoving
open Finset ChiralTTGeometry ChiralStaticAmbient
open scoped BigOperators
def normZ(z0:Vec):ℝ:=∑i:Axis,z0 i^2
def qZ(z0 s:Vec):ℝ:=(∑i:Axis,s i*z0 i^2)/normZ z0
def flowNorm(z0 s p:Vec)(x:ℝ):ℝ:=normZ (flowD z0 s p x)
def flowRad(z0 s p:Vec)(F:Three)(x:ℝ):Two:=nRad (flowD z0 s p x) F
def flowTheta(z0 s p:Vec)(x:ℝ):Vec:=applyStrain (flowVel s p x) (flowD z0 s p x)
def thetaPrime(z0 s p:Vec):Vec:=fun i=>(p i+(s i)^2)*z0 i
lemma actual_norm0(z0 s p:Vec):flowNorm z0 s p 0=normZ z0:=by unfold flowNorm normZ;simp_rw [actual_D0]
lemma actual_rad0(z0 s p:Vec)(F:Three)(i j:Axis):flowRad z0 s p F 0 i j=nRad z0 F i j:=by unfold flowRad nRad;simp_rw [actual_D0]
lemma actual_theta0(z0 s p:Vec)(i:Axis):flowTheta z0 s p 0 i=applyStrain s z0 i:=by simp [flowTheta,applyStrain,flowVel,actual_D0]
lemma actual_normJet(z0 s p:Vec)(hp:normZ z0≠0):HasDerivAt (flowNorm z0 s p) (2*qZ z0 s*normZ z0) 0:=by
 have J(i:Axis):HasDerivAt (fun x=>flowD z0 s p x i^2) (2*(s i*z0 i^2)) 0:=by
   apply ((actual_Djet z0 s p 0 i).fun_pow 2).congr_deriv;simp [flowVel,actual_D0] <;>ring
 unfold flowNorm normZ;apply (HasDerivAt.fun_sum (u:=univ) (fun i _=>J i)).congr_deriv
 unfold normZ at hp;unfold qZ normZ;rw [←mul_sum];field_simp [hp] <;>ring
lemma actual_radJet(z0 s p:Vec)(F:Three)(i j:Axis):HasDerivAt (fun x=>flowRad z0 s p F x i j) (nRad (applyStrain s z0) F i j) 0:=by
 unfold flowRad nRad
 apply (HasDerivAt.fun_sum (u:=univ) (fun c _=>(actual_Djet z0 s p 0 c).mul_const (F c i j))).congr_deriv
 simp [flowVel,actual_D0,applyStrain]
lemma actual_thetaTimeJet(z0 s p:Vec)(i:Axis):HasDerivAt (fun x=>flowTheta z0 s p x i) (thetaPrime z0 s p i) 0:=by
 unfold flowTheta applyStrain
 apply ((actual_velJet s p 0 i).fun_mul (actual_Djet z0 s p 0 i)).congr_deriv
 simp [flowVel,actual_D0,thetaPrime] <;>ring
def wedgeAt(z0 s:Vec)(F:Three)(i j k:Axis):ℝ:=wedge (applyStrain s z0) (nRad z0 F) i j k/normZ z0
def flowWTime(z0 s p:Vec)(F:Three)(x:ℝ)(i j k:Axis):ℝ:=wedge (flowTheta z0 s p x) (flowRad z0 s p F x) i j k/flowNorm z0 s p x
lemma actual_W0(z0 s p:Vec)(F:Three)(i j k:Axis):flowWTime z0 s p F 0 i j k=wedgeAt z0 s F i j k:=by
 unfold flowWTime wedgeAt wedge;rw [actual_norm0];simp_rw [actual_theta0,actual_rad0]
def wNumJet(z0 s p:Vec)(F:Three)(i j k:Axis):ℝ:=wedge (thetaPrime z0 s p) (nRad z0 F) i j k+wedge (applyStrain s z0) (nRad (applyStrain s z0) F) i j k
lemma actual_wNumJet(z0 s p:Vec)(F:Three)(i j k:Axis):HasDerivAt (fun x=>wedge (flowTheta z0 s p x) (flowRad z0 s p F x) i j k) (wNumJet z0 s p F i j k) 0:=by
 unfold wedge
 apply ((((actual_thetaTimeJet z0 s p i).fun_mul (actual_radJet z0 s p F j k)).fun_sub ((actual_thetaTimeJet z0 s p j).fun_mul (actual_radJet z0 s p F i k))).fun_add ((actual_thetaTimeJet z0 s p k).fun_mul (actual_radJet z0 s p F i j))).congr_deriv
 simp only [actual_theta0,actual_rad0];unfold wNumJet wedge;ring
def wPrime(z0 s p:Vec)(F:Three)(i j k:Axis):ℝ:=(wNumJet z0 s p F i j k-2*qZ z0 s*wedge (applyStrain s z0) (nRad z0 F) i j k)/normZ z0
lemma actual_WTimeJet(z0 s p:Vec)(F:Three)(i j k:Axis)(hp:normZ z0≠0):HasDerivAt (fun x=>flowWTime z0 s p F x i j k) (wPrime z0 s p F i j k) 0:=by
 unfold flowWTime;apply ((actual_wNumJet z0 s p F i j k).fun_div (actual_normJet z0 s p hp) (by rw [actual_norm0];exact hp)).congr_deriv
 rw [actual_norm0];unfold wPrime wedge;simp only [actual_theta0,actual_rad0];field_simp [hp] <;>ring
/-- Eraw is the actual C2 strain response from GeneralJet.response
with G=0, written on non-unit z frame (one factor a). -/
def Eraw(z0 s:Vec)(F:Three)(i j:Axis):ℝ:=nRad (applyStrain s z0) F i j-(2*qZ z0 s+s i+s j)*nRad z0 F i j
def EPair(z0 s:Vec)(F:Three)(i j k:Axis):ℝ:=wedge (applyStrain s z0) (Eraw z0 s F) i j k/normZ z0
/-- Crucial moving-coframe derivative: the two covariant strain
slots of Eraw exactly cancel the moving 3-form basis derivative. -/
theorem actual_Wcov(z0 s p:Vec)(F:Three)(i j k:Axis)(hp:normZ z0≠0):
 deriv (fun x=>flowWTime z0 s p F x i j k) 0-weight s i j k*flowWTime z0 s p F 0 i j k=wedgeAt z0 p F i j k+EPair z0 s F i j k:=by
 rw [(actual_WTimeJet z0 s p F i j k hp).deriv,actual_W0]
 unfold wPrime wNumJet thetaPrime wedgeAt EPair Eraw wedge weight applyStrain
 field_simp [hp] <;>ring
/-- Literal fixed-y BHS angular wedge current along moving original
coframe, using actual z=T u with u=y/d. -/
lemma actual_W_read(d s p y:Vec)(dn:∀i,d i≠0)(F:Three)(x:ℝ)(i j k:Axis):
 flowWedge (flowT d s p x) (flowVel s p x) F (flowU d s p y x) i j k=flowWTime (fun a=>d a*y a) s p F x i j k:=by
 have Z:z (flowT d s p x) (flowU d s p y x)=flowD (fun a=>d a*y a) s p x:=funext (actual_flowZ d s p y dn x)
 unfold flowWedge theta omega flowWTime flowTheta flowRad flowNorm normZ nRad rad Δ moment
 rw [Z];unfold wedge applyStrain;simp only [one_mul];ring
#print axioms actual_WTimeJet
#print axioms actual_Wcov
#print axioms actual_W_read
end AdS5CFT4.Moduli.ChiralMoving
