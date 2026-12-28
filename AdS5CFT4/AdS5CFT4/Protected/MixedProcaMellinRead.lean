import AdS5CFT4.Protected.MixedProcaFourContact
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! Gamma-slot read of the four explicitly integrated massive-vector
contact terms. The general unequal-charge contact Mellin
representation with coefficient π² Γ((ΣΔ−4)/2)/(2 ∏ΓΔ) is an
independent analytic transform input in this module (not a claim of
a proved all-weight contour theorem). Given that standard transform,
the result derives every shifted gamma and the spin-one residue
from the actual four-contact inverse already verified in position
space, not from an assumed form of the exchange amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead
open Real
def coeff(a b c e:ℝ):ℝ:=π^2*Gamma ((a+b+c+e-4)/2)/(2*Gamma a*Gamma b*Gamma c*Gamma e)
def C0(p:ℝ):ℝ:=π^2/(2*Gamma p)
lemma gamma2:Gamma 2=1:=by rw [show (2:ℝ)=1+1 by norm_num,Gamma_add_one (by norm_num: (1:ℝ)≠0),Gamma_one];norm_num
lemma gamma3:Gamma 3=2:=by rw [show (3:ℝ)=2+1 by norm_num,Gamma_add_one (by norm_num: (2:ℝ)≠0),gamma2];norm_num
lemma gamma_pred{p:ℝ}(hp:2≤p):Gamma p=(p-1)*Gamma (p-1):=by
 have e:=Gamma_add_one (s:=p-1) (by linarith: p-1≠0)
 simpa using e
lemma c_base{p:ℝ}(hp:2≤p):coeff 1 (p-1) 2 p=C0 p:=by
 unfold coeff C0
 rw [show (1+(p-1)+2+p-4)/2=p-1 by ring,Gamma_one,gamma2]
 have E:Gamma (p-1)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have F:Gamma p≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 field_simp [E,F] <;>ring
theorem c_marks{p:ℝ}(hp:2≤p):
 coeff 2 (p-1) 3 p=(p-1)/2*C0 p ∧
 coeff 2 (p-1) 2 (p+1)=(p-1)/p*C0 p ∧
 coeff 1 p 3 p=(1/2)*C0 p ∧
 coeff 1 p 2 (p+1)=1/p*C0 p:=by
 unfold coeff C0
 rw [show (2+(p-1)+3+p-4)/2=p by ring,show (2+(p-1)+2+(p+1)-4)/2=p by ring,
  show (1+p+3+p-4)/2=p by ring,show (1+p+2+(p+1)-4)/2=p by ring]
 simp only [Gamma_one,gamma2,gamma3,Gamma_add_one (by linarith:p≠0)]
 have F:Gamma p≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 have E:Gamma (p-1)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 constructor
 · simp_rw [gamma_pred hp]
   field_simp [E,show p-1≠0 by linarith] <;>ring
 constructor
 · simp_rw [gamma_pred hp]
   field_simp [E,show p-1≠0 by linarith,show p≠0 by linarith] <;>ring
 constructor <;>field_simp [F,show p≠0 by linarith] <;>ring
/-- Gamma shifts exactly correspond to the extra Q_ab^{-1} and
one positive pair distance Q_ij in each original contact integral. -/
def shiftRatio(d t:ℝ):ℝ:=Gamma (d-1)/Gamma d*(Gamma (t+1)/Gamma t)
lemma shifted_ratio{d t:ℝ}(hd:1<d)(ht:0<t):shiftRatio d t=t/(d-1):=by
 unfold shiftRatio
 have E:Gamma d=(d-1)*Gamma (d-1):=by simpa using Gamma_add_one (s:=d-1) (by linarith: d-1≠0)
 rw [E,Gamma_add_one ht.ne']
 field_simp [(Gamma_pos_of_pos (by linarith:0<d-1)).ne',(Gamma_pos_of_pos ht).ne',show d-1≠0 by linarith] <;>ring
-- 12=(a,b), 34=(c,e), 13=t, 14=u in the unshifted 2,p,2,p correlator.
def dab(p s:ℝ):ℝ:=(p+2-s)/2
def dac(t:ℝ):ℝ:=(4-t)/2
def dae(p u:ℝ):ℝ:=(p+2-u)/2
def dbe(p t:ℝ):ℝ:=(2*p-t)/2
def vectorTransform(p s t u:ℝ):ℝ:=1/p*(
 -2*coeff 2 (p-1) 3 p*shiftRatio (dab p s) (dac t)+
 p*coeff 2 (p-1) 2 (p+1)*shiftRatio (dab p s) (dae p u)+
 2*coeff 1 p 3 p*shiftRatio (dab p s) (dae p u)-
 p*coeff 1 p 2 (p+1)*shiftRatio (dab p s) (dbe p t))
/-- The pole numerator for the *unequal* external charges carries the
massive-longitudinal correction (p−2)²/p. At p=2 it is just t−u.
This is a real open gamma patch; analytic continuation of the Mellin
representation to physical contours is not asserted by this lemma. -/
theorem reduced_vector{p s t u:ℝ}(hp:2≤p)(hs:s<p)(ht:t<4)(hu:u<p+2):
 vectorTransform p s t u=C0 p*(p*(t-u)+(p-2)^2)/(p*(p-s)):=by
 obtain ⟨A,B,C,D⟩:=c_marks hp
 have h1:1<dab p s:=by unfold dab;linarith
 have h2:0<dac t:=by unfold dac;linarith
 have h3:0<dae p u:=by unfold dae;linarith
 have h4:0<dbe p t:=by unfold dbe;linarith
 unfold vectorTransform
 rw [A,B,C,D]
 simp only [shifted_ratio h1 h2,shifted_ratio h1 h3,shifted_ratio h1 h4]
 unfold dab dac dae dbe
 simp_rw [show (p+2-s)/2-1=(p-s)/2 by ring]
 field_simp [show p≠0 by linarith,show p-s≠0 by linarith,show (p+2-s)/2-1≠0 by linarith] <;>ring
lemma reduced_scalar{p s:ℝ}(hp:2≤p)(hs:s<p):
 coeff 1 (p-1) 2 p/(4*(p-1))*Gamma (dab p s-1)/Gamma (dab p s)=C0 p/(2*(p-1)*(p-s)):=by
 have hd:1<dab p s:=by unfold dab;linarith
 have E:Gamma (dab p s)=(dab p s-1)*Gamma (dab p s-1):=by simpa using Gamma_add_one (s:=dab p s-1) (by linarith: dab p s-1≠0)
 have G:Gamma (dab p s-1)/Gamma (dab p s)=1/(dab p s-1):=by
   rw [E]
   field_simp [(Gamma_pos_of_pos (by linarith:0<dab p s-1)).ne',show dab p s-1≠0 by linarith]
 rw [c_base hp]
 calc
  _=C0 p/(4*(p-1))*(Gamma (dab p s-1)/Gamma (dab p s)):=by ring
  _=_:=by rw [G];unfold dab;rw [show (p+2-s)/2-1=(p-s)/2 by ring];field_simp [show p-s≠0 by linarith,show p-1≠0 by linarith] <;>ring
/-- On the exchange constraint s+t+u=2p+4, the residue evaluated
at s=p is the first-degree Mack polynomial. -/
theorem pole_numerator{p t u:ℝ}(hp:2≤p)(h:t+u=p+4):
 (p*(t-u)+(p-2)^2)/p=2*(t-4+2/p):=by
 field_simp [show p≠0 by linarith]
 linear_combination -p*h
end AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead.reduced_vector
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead.reduced_scalar
