import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.SE5ChiralScalarClosure
open Real
/-- Original Einstein-frame reduced scalar potential (minus Lpot).
 ξ=ρ exp(iθ), χ=iξ, τ=i; Z=1−6ρ². The other form
 sectors previously set to zero in 1003.5642 §3.4.7 are inputs. -/
def w(u v a b:ℝ):ℝ:=exp (a*u+b*v)
def z(r:ℝ):ℝ:=1-6*r^2
def pot(u v r:ℝ):ℝ:= -24*w u v (-14/3) (-2/3)+4*w u v (-20/3) (4/3)+8*w u v (-32/3) (-8/3)*z r^2+72*w u v (-20/3) (-8/3)*r^2
def grad(u v r p q h:ℝ):ℝ:=
 -24*((-14/3)*p+(-2/3)*q)*w u v (-14/3) (-2/3)+4*((-20/3)*p+(4/3)*q)*w u v (-20/3) (4/3)+
 8*w u v (-32/3) (-8/3)*(((-32/3)*p+(-8/3)*q)*z r^2-24*z r*r*h)+
 72*w u v (-20/3) (-8/3)*(((-20/3)*p+(-8/3)*q)*r^2+2*r*h)
lemma wJet(u v p q a b:ℝ):HasDerivAt (fun t=>w (u+t*p) (v+t*q) a b) ((a*p+b*q)*w u v a b) 0:=by
 have E:(fun t:ℝ=>w (u+t*p) (v+t*q) a b)=fun t=>exp (a*u+b*v+t*(a*p+b*q)):=by
  funext t;unfold w;congr 1 <;>ring
 rw [E]
 apply ((((hasDerivAt_id' (0:ℝ)).mul_const (a*p+b*q)).const_add (a*u+b*v)).exp).congr_deriv
 simp [w] <;>ring
lemma actual_pot_gradient(u v r p q h:ℝ):HasDerivAt (fun t=>pot (u+t*p) (v+t*q) (r+t*h)) (grad u v r p q h) 0:=by
 have R:=((hasDerivAt_id' (0:ℝ)).mul_const h).const_add r
 have R2:=R.fun_pow 2
 have Z2:=((R2.const_mul 6).const_sub 1).fun_pow 2
 have G:=((((wJet u v p q (-14/3) (-2/3)).const_mul (-24)).add ((wJet u v p q (-20/3) (4/3)).const_mul 4)).add (((wJet u v p q (-32/3) (-8/3)).mul Z2).const_mul 8)).add (((wJet u v p q (-20/3) (-8/3)).mul R2).const_mul 72)
 convert G using 1
 · funext t;unfold pot z;simp only [Pi.add_apply,Pi.mul_apply];ring
 · simp [grad,z] <;>ring
-- Exact nonlinear embedding (3.37), not merely linear removal.
def s (r:ℝ):ℝ:=1-4*r^2
def U(r:ℝ):ℝ:=log (s r)/4
lemma actual_lift_metric(r:ℝ)(hs:0<s r):exp (4*U r)=s r:=by
 rw [show 4*U r=log (s r) by unfold U;ring,Real.exp_log hs]
lemma lift_weights(r:ℝ)(hs:0<s r):
 w (U r) (-U r) (-14/3) (-2/3)=1/s r ∧
 w (U r) (-U r) (-20/3) (4/3)=1/(s r)^2 ∧
 w (U r) (-U r) (-32/3) (-8/3)=1/(s r)^2 ∧
 w (U r) (-U r) (-20/3) (-8/3)=1/s r:=by
 have e1:exp (-4*U r)=1/s r:=by rw [show -4*U r=-(4*U r) by ring,Real.exp_neg,actual_lift_metric r hs];ring
 have e2:exp (-8*U r)=1/(s r)^2:=by rw [show -8*U r=(-4*U r)+(-4*U r) by ring,Real.exp_add,e1];ring
 unfold w
 refine ⟨?_,?_,?_,?_⟩
 · rw [show (-14/3)*U r+(-2/3)*(-U r)= -4*U r by ring,e1]
 · rw [show (-20/3)*U r+(4/3)*(-U r)= -8*U r by ring,e2]
 · rw [show (-32/3)*U r+(-8/3)*(-U r)= -8*U r by ring,e2]
 · rw [show (-20/3)*U r+(-8/3)*(-U r)= -4*U r by ring,e1]
lemma actual_pot_read(r:ℝ)(hs:0<s r):
 pot (U r) (-U r) r= -12*z r/(s r)^2 ∧
 grad (U r) (-U r) r 0 1 0=0 ∧
 grad (U r) (-U r) r 1 0 0= -2*r*grad (U r) (-U r) r 0 0 1:=by
 obtain ⟨a,b,c,d⟩:=lift_weights r hs
 constructor
 · unfold pot;rw [a,b,c,d];field_simp [hs.ne'];unfold s z;ring
 constructor <;>unfold grad <;>rw [a,b,c,d] <;>field_simp [hs.ne'] <;>unfold s z <;>ring
lemma sJet(r:ℝ):HasDerivAt s (-8*r) r:=by
 convert (((hasDerivAt_pow 2 r).const_mul (4:ℝ)).const_sub 1) using 1
 · funext t; unfold s; ring
 · norm_num <;> ring
lemma actual_U_first(r:ℝ)(hs:0<s r):HasDerivAt U (-2*r/s r) r:=by
 apply (((sJet r).log hs.ne').div_const 4).congr_deriv
 ring
lemma actual_U_second(r:ℝ)(hs:0<s r):HasDerivAt (fun x=> -2*x/s x) (-2*(1+4*r^2)/(s r)^2) r:=by
 apply (((hasDerivAt_id' r).const_mul (-2)).div (sJet r) hs.ne').congr_deriv
 field_simp [hs.ne'];unfold s;ring
/-- X=|dρ|² and Y=|P|² are arbitrary real Lorentz contractions.
 B=□ρ. True chain rule and previous scalar jets determine □U.
 From (3.11), the U,V gauge-kinetic derivatives both equal
 (−4/3)|F|²+(4/3)|K2|² at U+V=0, independently K2=−F. -/
def boxU(r X B:ℝ):ℝ:= -2*r*B/s r-2*(1+4*r^2)*X/(s r)^2
-- Original independent scalar Euler rows after the embedding;
-- K1=−4ρ²P, ∂ρK1=−8ρP at fixed A,E.
def eR(r X Y B:ℝ):ℝ:=16*B/s r+128*r*X/(s r)^2-16*r*Y/s r-128*r^3*Y/(s r)^2-grad (U r) (-U r) r 0 0 1
def eU(r X Y B f2 k2:ℝ):ℝ:=16*boxU r X B+32*(X+r^2*Y)/s r+256*r^4*Y/(s r)^2-(4/3)*f2+(4/3)*k2-grad (U r) (-U r) r 1 0 0
def eV(r f2 k2:ℝ):ℝ:= -(4/3)*f2+(4/3)*k2-grad (U r) (-U r) r 0 1 0
theorem actual_independent_Euler(r X Y B f2:ℝ)(hs:0<s r):
 eV r f2 f2=0 ∧ eU r X Y B f2 f2= -2*r*eR r X Y B:=by
 have H:=(actual_pot_read r hs).2
 constructor
 · unfold eV;rw [H.1];ring
 · unfold eU eR boxU;rw [H.2];field_simp [hs.ne'];unfold s;ring
/-- Real scalar kinetic contraction from the literal (3.11),
 including K1² and U,V cross kinetic. -/
lemma actual_induced_kinetic(r X Y:ℝ)(hs:0<s r):
 -(28/3)*((-2*r/s r)^2*X)-(8/3)*((-2*r/s r)*(2*r/s r)*X)-(4/3)*((2*r/s r)^2*X)-8*(X+r^2*Y)/s r-32*r^4*Y/(s r)^2= -8*(X+r^2*Y)/(s r)^2:=by
 field_simp [hs.ne'];unfold s;ring
#print axioms actual_pot_gradient
#print axioms actual_pot_read
#print axioms actual_U_first
#print axioms actual_U_second
#print axioms actual_independent_Euler
#print axioms actual_induced_kinetic
end AdS5CFT4.Moduli.SE5ChiralScalarClosure
