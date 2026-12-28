import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.SE5ChiralGaugeClosure
open Complex
abbrev Axis:=Fin 5
abbrev One:=Axis→ℝ
abbrev Two:=Axis→Axis→ℝ
abbrev Four:=Axis→Axis→Axis→Axis→ℝ
def s (r:ℝ):ℝ:=1-4*r^2
/-- Original Eq3.9 complex contribution to K1. Evaluated in local
 phase frame; arbitrary gauge-invariant P=dθ−3A and radial jet u. -/
def rawK(x y dx dy:ℂ):ℂ:=star x*dy+x*star dy-y*star dx-star y*dx
lemma actual_K1_chiral(r u p:ℝ):
 rawK r (I*r) (u+I*r*p) (I*(u+I*r*p))=(-4*r^2*p:ℝ):=by
 apply Complex.ext <;>simp [rawK,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,pow_two] <;>ring
/-- K2=dE; topological term −A1∧K2∧K2 from (3.13).
 Ordinary fully alternating component convention. -/
def wedge4(F G:Two)(a b c d:Axis):ℝ:=F a b*G c d-F a c*G b d+F a d*G b c+F b c*G a d-F b d*G a c+F c d*G a b
def wedge14(A:One)(Q:Four):ℝ:=A 0*Q 1 2 3 4-A 1*Q 0 2 3 4+A 2*Q 0 1 3 4-A 3*Q 0 1 2 4+A 4*Q 0 1 2 3
def CS(A:One)(K:Two):ℝ:= -wedge14 A (wedge4 K K)
lemma quadJet(n c d:ℝ):HasDerivAt (fun t=>n+2*t*c+t^2*d) (2*c) 0:=by
 convert (((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const c).const_add n).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const d)) using 1 <;>simp <;>ring
lemma actual_CS_E(A:One)(K D:Two):HasDerivAt (fun t=>CS A (fun i j=>K i j+t*D i j)) (-2*wedge14 A (wedge4 D K)) 0:=by
 have E:(fun t=>CS A (fun i j=>K i j+t*D i j))=fun t=>CS A K+2*t*(-wedge14 A (wedge4 D K))+t^2*CS A D:=by
  funext t;unfold CS wedge14 wedge4;ring
 rw [E]
 apply (quadJet (CS A K) (-wedge14 A (wedge4 D K)) (CS A D)).congr_deriv;ring
lemma actual_CS_A(A dA:One)(K:Two):HasDerivAt (fun t=>CS (fun i=>A i+t*dA i) K) (-wedge14 dA (wedge4 K K)) 0:=by
 have E:(fun t=>CS (fun i=>A i+t*dA i) K)=fun t=>CS A K+t*(-wedge14 dA (wedge4 K K)):=by
  funext t;unfold CS wedge14;ring
 rw [E];simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (-wedge14 dA (wedge4 K K))).const_add (CS A K)
/-- Original kinetic of phase and K1 evaluated after metric lift
 but with *independent* variation of A,E,h,θ. The six real
 Gram data are unrestricted Lorentz scalar contractions. -/
def pathKin(r n c d N C D t:ℝ):ℝ:= -8*r^2/s r*(n+2*t*c+t^2*d)-2/(s r)^2*(N+2*t*C+t^2*D)
lemma actual_kin_variation(r n c d N C D:ℝ):HasDerivAt (pathKin r n c d N C D) (-16*r^2/s r*c-4/(s r)^2*C) 0:=by
 apply ((((quadJet n c d).const_mul (-8*r^2/s r)).sub ((quadJet N C D).const_mul (2/(s r)^2)))).congr_deriv
 ring
/-- ∂A P=−3δA, ∂A K1=(12ρ²−2)δA, ∂E K1=−2δE; 
 these are at fixed other original fields, not varied after E=−A. -/
lemma actual_A_current(r p k:ℝ): -16*r^2/s r*(-3*p)-4/(s r)^2*((12*r^2-2)*k)=(8-48*r^2)/(s r)^2*k+48*r^2/s r*p:=by ring
lemma actual_E_current(r k:ℝ): -4/(s r)^2*(-2*k)=8/(s r)^2*k:=by ring
lemma wedge_negR(F G:Two)(a b c d:Axis):wedge4 F (fun i j=> -G i j) a b c d= -wedge4 F G a b c d:=by unfold wedge4;ring
lemma wedge_negBoth(F:Two)(a b c d:Axis):wedge4 (fun i j=> -F i j) (fun i j=> -F i j) a b c d=wedge4 F F a b c d:=by unfold wedge4;ring
/-- True compact-support exterior IBP: d(δE∧*K2)=dδE∧*K2−δE∧d*K2;
 d(A∧δE∧K2)=δE∧F∧K2−A∧dδE∧K2 (dK2=0).
 Hence independent E row is −2 d*K2+8s⁻²*K1−2 F∧K2.
 At U+V=0 Maxwell kinetic coefficients are constant. The scalar
 k,p are actual components of *K1,*P on the same four arguments. -/
def EulerE(r dK k:ℝ)(F K:Two)(a b c d:Axis):ℝ:= -2*dK+8/(s r)^2*k-2*wedge4 F K a b c d
def EulerA(r dF k p:ℝ)(K:Two)(a b c d:Axis):ℝ:= -dF+(8-48*r^2)/(s r)^2*k+48*r^2/s r*p-wedge4 K K a b c d
def retained(r dF p:ℝ)(F:Two)(a b c d:Axis):ℝ:=dF+wedge4 F F a b c d-16*r^2/(s r)^2*p
/-- h=0,E=−A fixes K1=−4ρ²P,K2=−F; the original massive
 vector residual is the same massless U(1) equation. -/
theorem actual_vector_closure(r dF p:ℝ)(F:Two)(a b c d:Axis)(hs:0<s r):
 EulerA r dF (-4*r^2*p) p (fun i j=> -F i j) a b c d= -retained r dF p F a b c d ∧
 EulerE r (-dF) (-4*r^2*p) F (fun i j=> -F i j) a b c d=2*retained r dF p F a b c d:=by
 constructor
 · unfold EulerA retained;rw [wedge_negBoth];field_simp [hs.ne'];unfold s;ring
 · unfold EulerE retained;rw [wedge_negR];ring
/-- Primitive fluxes before taking exterior derivative in actual h,θ
 Euler rows from (3.11). Their variations are δK1=dδh or
 δP=dδθ, δK1=−4ρ²dδθ. IBP for scalar variation gives d of
 these primitive four-forms. -/
lemma actual_phase_auxiliary(r p:ℝ)(hs:0<s r):
 16*r^2/s r*p-16*r^2/(s r)^2*(-4*r^2*p)=16*r^2/(s r)^2*p ∧
 4/(s r)^2*(-4*r^2*p)= -16*r^2/(s r)^2*p:=by
 constructor
 · field_simp [hs.ne'];unfold s;ring
 · ring
-- A_here=2 A_Gubser/3, charge 3 -> 2, F∧*F=F_{μν}F^{μν}/2.
lemma actual_gauge_units(a f:ℝ):3*(2*a/3)=2*a ∧ -(3/4)*(2/3)^2*f= -(1/3)*f:=by constructor <;>ring
#print axioms actual_K1_chiral
#print axioms actual_CS_E
#print axioms actual_CS_A
#print axioms actual_kin_variation
#print axioms actual_vector_closure
#print axioms actual_phase_auxiliary
#print axioms actual_gauge_units
end AdS5CFT4.Moduli.SE5ChiralGaugeClosure
