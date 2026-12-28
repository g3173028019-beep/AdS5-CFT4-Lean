import AdS5CFT4.Moduli.TenS5ChiralMovingAngular
import AdS5CFT4.Moduli.TenS5ChiralZeroJetAcceleration
noncomputable section
namespace AdS5CFT4.Moduli.ChiralMoving
open Finset Real ChiralTTGeometry ChiralStaticAmbient
open ChiralZeroJetAcceleration (clock actual_clockJet)
open scoped BigOperators
def flowVel(s p:Vec)(x:ℝ)(i:Axis):ℝ:=s i+p i*x
def flowD(d s p:Vec)(x:ℝ)(i:Axis):ℝ:=d i*exp (s i*x+p i*clock x)
lemma actual_D0(d s p:Vec)(i:Axis):flowD d s p 0 i=d i:=by simp [flowD,clock]
lemma actual_velJet(s p:Vec)(x:ℝ)(i:Axis):HasDerivAt (fun t=>flowVel s p t i) (p i) x:=by
 unfold flowVel;apply (((hasDerivAt_id' x).const_mul (p i)).const_add (s i)).congr_deriv;norm_num
lemma actual_Djet(d s p:Vec)(x:ℝ)(i:Axis):HasDerivAt (fun t=>flowD d s p t i) (flowVel s p x i*flowD d s p x i) x:=by
 have H:HasDerivAt (fun t=>s i*t+p i*clock t) (flowVel s p x i) x:=by
   apply (((hasDerivAt_id' x).const_mul (s i)).fun_add ((actual_clockJet x).const_mul (p i))).congr_deriv
   unfold flowVel;ring
 unfold flowD;apply ((H.exp).const_mul (d i)).congr_deriv;ring
lemma actual_Tjet(d s p:Vec)(x:ℝ)(i:Axis):HasDerivAt (fun t=>(flowD d s p t i)^2) (2*(flowVel s p x i*(flowD d s p x i)^2)) x:=by
 apply ((actual_Djet d s p x i).fun_pow 2).congr_deriv;ring
/-- Actual second T-entry derivative; inertial four-squared term is
needed in original scalar kinetic matrix, not dropped by hand. -/
theorem actual_Tsecond(d s p:Vec)(i:Axis):deriv (fun t=>deriv (fun x=>(flowD d s p x i)^2) t) 0=2*p i*(d i)^2+4*(s i)^2*(d i)^2:=by
 have E:(fun t=>deriv (fun x=>(flowD d s p x i)^2) t)=(fun t=>2*(flowVel s p t i*(flowD d s p t i)^2)):=by funext t;exact (actual_Tjet d s p t i).deriv
 rw [E]
 have H:=((actual_velJet s p 0 i).fun_mul (actual_Tjet d s p 0 i)).const_mul 2
 rw [H.deriv];simp [flowVel,actual_D0] <;>ring
lemma actual_flow_det(d s p:Vec)(hd:∏i:Axis,d i=1)(hs:∑i:Axis,s i=0)(hp:∑i:Axis,p i=0)(x:ℝ):∏i:Axis,flowD d s p x i=1:=by
 unfold flowD;rw [prod_mul_distrib,hd,←exp_sum,sum_add_distrib,←sum_mul,←sum_mul,hs,hp];simp
def flowT(d s p:Vec)(x:ℝ):Vec:=fun i=>(flowD d s p x i)^2
def flowU(d s p y:Vec)(x:ℝ):Vec:=fun i=>y i/(flowD d s p x i)
/-- Original fixed round-coordinate y, moving internal anisotropic
coframe e^i=dy^i/d_i(x) and ellipsoid u=y/d_i(x), z=T u. -/
lemma actual_flowZ(d s p y:Vec)(dn:∀i,d i≠0)(x:ℝ)(i:Axis):z (flowT d s p x) (flowU d s p y x) i=flowD (fun j=>d j*y j) s p x i:=by
 unfold z flowT flowU flowD;field_simp [dn i,exp_ne_zero] <;>ring
def den3(d s p:Vec)(x:ℝ)(i j k:Axis):ℝ:=flowD d s p x i*flowD d s p x j*flowD d s p x k
def den30(d:Vec)(i j k:Axis):ℝ:=d i*d j*d k
lemma actual_den3Jet(d s p:Vec)(i j k:Axis):HasDerivAt (fun x=>den3 d s p x i j k) (weight s i j k*den30 d i j k) 0:=by
 unfold den3 den30;apply (((actual_Djet d s p 0 i).fun_mul (actual_Djet d s p 0 j)).fun_mul (actual_Djet d s p 0 k)).congr_deriv
 simp [actual_D0,flowVel,weight] <;>ring
/-- B3 is the actual ambient Hodge-current component expressed in
moving anisotropic e^i. In original fixed-y coordinates B3/(d_i d_j d_k).
J is the external Hodge density along spacelike normal, J'/J=h.
Original exterior derivative yields the exact connection/friction
term, without differentiating the moving chart as a fixed frame. -/
theorem actual_weighted_derivative(d s p:Vec)(dn:∀i,d i≠0)(i j k:Axis)(J B:ℝ→ℝ)(h B1:ℝ)(Jn:J 0≠0)
 (hJ:HasDerivAt J (h*J 0) 0)(hB:HasDerivAt B B1 0):
 (den30 d i j k/J 0)*deriv (fun x=>J x*B x/den3 d s p x i j k) 0=B1+h*B 0-weight s i j k*B 0:=by
 have hn:den3 d s p 0 i j k≠0:=by simp [den3,actual_D0,dn]
 have H:=(hJ.fun_mul hB).fun_div (actual_den3Jet d s p i j k) hn
 rw [H.deriv];simp only [den3,den30,actual_D0]
 field_simp [Jn,dn i,dn j,dn k] <;>ring
#print axioms actual_Tsecond
#print axioms actual_flow_det
#print axioms actual_flowZ
#print axioms actual_weighted_derivative
end AdS5CFT4.Moduli.ChiralMoving
