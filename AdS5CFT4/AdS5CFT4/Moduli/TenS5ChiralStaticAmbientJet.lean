import AdS5CFT4.Moduli.TenS5ChiralTTGeometry
import Mathlib.Analysis.Calculus.Deriv.Pow
noncomputable section
namespace AdS5CFT4.Moduli.ChiralStaticAmbient
open Finset Real AdS5CFT4.Moduli.ChiralTTGeometry
open scoped BigOperators
abbrev Three:=Axis→Axis→Axis→ℝ
abbrev Two:=Axis→Axis→ℝ
def line(u:Vec)(a:Axis)(x:ℝ):Vec:=fun i=>u i+x*delta a i
def z(t u:Vec):Vec:=fun i=>t i*u i
def rad(t:Vec)(F:Three)(u:Vec):Two:=fun i j=>∑c:Axis,z t u c*F c i j
def moment(v t u:Vec):ℝ:=∑c:Axis,v c*(z t u c)^2
def Δ(t u:Vec):ℝ:=moment (fun _=>1) t u
def r(t u:Vec):ℝ:=moment t t u/Δ t u
def sqT(t:Vec):Vec:=fun i=>t i^2
lemma line0(u:Vec)(a:Axis):line u a 0=u:=by funext i;simp [line]
lemma actual_zJet(t u:Vec)(a c:Axis):HasDerivAt (fun x=>z t (line u a x) c) (t c*delta a c) 0:=by
 unfold z line
 apply ((((hasDerivAt_id' (0:ℝ)).mul_const (delta a c)).const_add (u c)).const_mul (t c)).congr_deriv
 simp
lemma actual_radJet(t:Vec)(F:Three)(u:Vec)(a i j:Axis):HasDerivAt (fun x=>rad t F (line u a x) i j) (t a*F a i j) 0:=by
 unfold rad
 apply (HasDerivAt.fun_sum (u:=univ) (fun c _=>(actual_zJet t u a c).mul_const (F c i j))).congr_deriv
 simp [delta,mul_ite,ite_mul,eq_comm]
lemma actual_momentJet(v t u:Vec)(a:Axis):HasDerivAt (fun x=>moment v t (line u a x)) (2*v a*t a*z t u a) 0:=by
 have H(c:Axis):HasDerivAt (fun x=>v c*(z t (line u a x) c)^2) (v c*(2*z t u c*(t c*delta a c))) 0:=by
   apply (((actual_zJet t u a c).fun_pow 2).const_mul (v c)).congr_deriv
   rw [line0];norm_num <;>ring
 unfold moment;apply (HasDerivAt.fun_sum (u:=univ) (fun c _=>H c)).congr_deriv
 simp [delta,mul_ite,ite_mul,eq_comm] <;>ring
lemma actual_ΔJet(t u:Vec)(a:Axis):HasDerivAt (fun x=>Δ t (line u a x)) (2*t a*z t u a) 0:=by unfold Δ;simpa using actual_momentJet (fun _=>1) t u a
lemma actual_rJet(t u:Vec)(a:Axis)(hp:Δ t u≠0):HasDerivAt (fun x=>r t (line u a x)) (2*(t a^2*z t u a-r t u*t a*z t u a)/Δ t u) 0:=by
 unfold r
 apply ((actual_momentJet t t u a).div (actual_ΔJet t u a) (by rw [line0];exact hp)).congr_deriv
 rw [line0];field_simp [hp] <;>ring
def omega(t:Vec)(F:Three)(u:Vec):Two:=fun i j=>rad t F u i j/Δ t u
lemma actual_omegaJet(t:Vec)(F:Three)(u:Vec)(a i j:Axis)(hp:Δ t u≠0):
 HasDerivAt (fun x=>omega t F (line u a x) i j) ((t a*F a i j-2*t a*z t u a*rad t F u i j/Δ t u)/Δ t u) 0:=by
 unfold omega;apply ((actual_radJet t F u a i j).div (actual_ΔJet t u a) (by rw [line0];exact hp)).congr_deriv
 rw [line0];field_simp [hp] <;>ring
/-- Exterior derivative of original tangent form by ambient restriction
(d pullback=pullback d), not guessed eigenvalues. -/
def extD(H:Vec→Two)(u:Vec)(i j k:Axis):ℝ:=deriv (fun x=>H (line u i x) j k) 0-deriv (fun x=>H (line u j x) i k) 0+deriv (fun x=>H (line u k x) i j) 0
def weight(t:Vec)(i j k:Axis):ℝ:=t i+t j+t k
def wedge(v:Vec)(F:Two)(i j k:Axis):ℝ:=v i*F j k-v j*F i k+v k*F i j
theorem actual_dRad(t:Vec)(F:Three)(u:Vec)(i j k:Axis)(swap:F j i k= -F i j k)(cyc:F k i j=F i j k):
 extD (rad t F) u i j k=weight t i j k*F i j k:=by unfold extD weight;rw [(actual_radJet t F u i j k).deriv,(actual_radJet t F u j i k).deriv,(actual_radJet t F u k i j).deriv,swap,cyc];ring
theorem actual_dOmega(t:Vec)(F:Three)(u:Vec)(i j k:Axis)(hp:Δ t u≠0)(swap:F j i k= -F i j k)(cyc:F k i j=F i j k):
 Δ t u*extD (omega t F) u i j k=weight t i j k*F i j k-2*wedge (fun a=>t a*z t u a) (rad t F u) i j k/Δ t u:=by
 unfold extD weight wedge;rw [(actual_omegaJet t F u i j k hp).deriv,(actual_omegaJet t F u j i k hp).deriv,(actual_omegaJet t F u k i j hp).deriv,swap,cyc]
 field_simp [hp] <;>ring
/-- H is real component of a³ *_m dω paired with complementary
chiral triple: minus other triple sum rad −2 rad(T²u)+2r rad(Tu).
Next actual Hodge coframe shows this is original magnetic equation. -/
def Hfun(t:Vec)(F:Three)(other:ℝ)(u:Vec):Two:=fun i j=> -other*rad t F u i j-2*rad (sqT t) F u i j+2*r t u*rad t F u i j
lemma actual_HJet(t:Vec)(F:Three)(other:ℝ)(u:Vec)(a i j:Axis)(hp:Δ t u≠0):
 HasDerivAt (fun x=>Hfun t F other (line u a x) i j)
 (-other*t a*F a i j-2*t a^2*F a i j+2*(2*(t a^2*z t u a-r t u*t a*z t u a)/Δ t u*rad t F u i j+r t u*t a*F a i j)) 0:=by
 unfold Hfun
 apply ((((actual_radJet t F u a i j).const_mul (-other)).fun_sub ((actual_radJet (sqT t) F u a i j).const_mul 2)).fun_add (((actual_rJet t u a hp).const_mul 2).fun_mul (actual_radJet t F u a i j))).congr_deriv
 simp only [line0,sqT];ring
#print axioms actual_radJet
#print axioms actual_momentJet
#print axioms actual_rJet
#print axioms actual_dRad
#print axioms actual_dOmega
#print axioms actual_HJet
end AdS5CFT4.Moduli.ChiralStaticAmbient
