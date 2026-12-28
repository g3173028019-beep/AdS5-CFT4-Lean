import AdS5CFT4.Protected.GlobalGravityUnequalGround
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace AdS5CFT4.Protected.GlobalRealOscillon
open Real Polynomial MeasureTheory Filter
open scoped Polynomial Interval Topology
abbrev P:=ℝ[X]
def dc:P:=C (1/3)*X^4-C (4/15)*X^5
def ds:P:=C (4/15)*X^5
def mc:P:=C (1/9)*(1-X)^3*(3*X+1)
def ms:P:=C (1/9)*(1-X)^2*(3*X^2+2*X+1)
def red(u θ:ℝ):ℝ:=dc.eval u*cos θ^2+ds.eval u*sin θ^2
def mass(u θ:ℝ):ℝ:=mc.eval u*cos θ^2+ms.eval u*sin θ^2
/-- Compact actual first-order radial constraints (d_u,m_u)
from R−(∂φ)²/2, unit leading amplitude φ=u² cosθ. -/
theorem compact_constraint_jet(u θ:ℝ):
 HasDerivAt (fun v=>red v θ) (4/3*(u^3*(1-u)*cos θ^2+u^4*sin θ^2)) u ∧
 HasDerivAt (fun v=>mass v θ) (-4/3*(u*(1-u)^2*cos θ^2+u^2*(1-u)*sin θ^2)) u:=by
 constructor
 · convert ((dc.hasDerivAt u).mul_const (cos θ^2)).add ((ds.hasDerivAt u).mul_const (sin θ^2)) using 1
   · rfl
   · norm_num [dc,ds,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow];ring
 · convert ((mc.hasDerivAt u).mul_const (cos θ^2)).add ((ms.hasDerivAt u).mul_const (sin θ^2)) using 1
   · rfl
   · norm_num [mc,ms,Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow,Polynomial.derivative_add];ring

theorem genuine_time_mass(u θ:ℝ):HasDerivAt (fun t=>mass u t) (4/3*u^2*(1-u)^2*sin θ*cos θ) θ:=by
 convert (((hasDerivAt_cos θ).pow 2).const_mul (mc.eval u)).add (((hasDerivAt_sin θ).pow 2).const_mul (ms.eval u)) using 1
 · rfl
 · norm_num [mc,ms];ring
lemma constraint_boundaries(θ:ℝ):red 0 θ=0∧mass 1 θ=0:=by norm_num [red,mass,dc,ds,mc,ms]

def k0:P:=C (1/18)*X^4-C (1/9)*X^3-C (1/9)*X^2
def k2:P:=C (1/6)*X^4-C (1/15)*X^5
lemma metric_correction(u θ:ℝ)(hu:u<1):
 -u^2*mass u θ/(1-u)-red u θ=k0.eval u+k2.eval u*cos (2*θ):=by
 rw [cos_two_mul]
 unfold red mass
 rw [show sin θ^2=1-cos θ^2 by nlinarith [sin_sq_add_cos_sq θ] ]
 norm_num [mc,ms,dc,ds,k0,k2]
 field_simp [show 1-u≠0 by linarith] <;>ring
/-- Direct compactification of actual wave density factors
r³F times |du/dr| and r³/F divided by |du/dr|. -/
def p0(u:ℝ):ℝ:=2*(1-u)^2/u
def w0(u:ℝ):ℝ:=(1-u)/(2*u^2)
lemma actual_weights(r:ℝ)(hr:0<r):let u:ℝ:=1/(1+r^2)
 r^3*(1+r^2)*(2*r*u^2)=p0 u ∧ (r^3/(1+r^2))/(2*r*u^2)=w0 u:=by
 dsimp;unfold p0 w0
 have F:0<1+r^2:=by positivity
 constructor <;>field_simp [hr.ne',F.ne'] <;>ring
/-- Actual harmonic readouts from k0+k2 cos2θ. -/
lemma radial_harmonic(k h θ:ℝ):(k+h*cos (2*θ))*cos θ=(k+h/2)*cos θ+h/2*cos (3*θ):=by rw [cos_two_mul,cos_three_mul];ring
lemma time_harmonic(k h e θ:ℝ):HasDerivAt (fun t=>(k+h*cos (2*t))*(-e*sin t))
 (-e*((k-h/2)*cos θ+3*h/2*cos (3*θ))) θ:=by
 have T:=((hasDerivAt_id' θ).const_mul 2)
 convert (((T.cos.const_mul h).const_add k).mul ((hasDerivAt_sin θ).const_mul (-e))) using 1
 rw [cos_two_mul,sin_two_mul,cos_three_mul]
 linear_combination -4*e*h*cos θ*(sin_sq_add_cos_sq θ)
/-- Original physical wave flux on an actual normalizable u²P. -/
def fluxP(f:P):P:=C 2*(1-X)^2*(C 2*f+X*f.derivative)
lemma true_flux(f:P)(u:ℝ)(hu:0<u):p0 u*deriv (fun x=>x^2*f.eval x) u=(fluxP f).eval u:=by
 have D:=((hasDerivAt_pow 2 u).mul (f.hasDerivAt u)).deriv
 change p0 u * deriv ((fun x:ℝ=>x^2) * fun x=>f.eval x) u = _
 rw [D];norm_num [p0,fluxP];field_simp [hu.ne'] <;>ring

def wave(ω:ℝ)(f:P):P:= -C (ω^2/2)*(1-X)*f-(fluxP f).derivative
lemma actual_operator(ω:ℝ)(f:P)(u:ℝ)(hu:0<u):
 -ω^2*w0 u*(u^2*f.eval u)-deriv (fun x=>p0 x*deriv (fun y=>y^2*f.eval y) x) u=(wave ω f).eval u:=by
 have E:(fun x=>p0 x*deriv (fun y=>y^2*f.eval y) x)=ᶠ[𝓝 u](fun x=>(fluxP f).eval x):=(eventually_gt_nhds hu).mono fun x hx=>true_flux f x hx
 rw [E.deriv_eq,((fluxP f).hasDerivAt u).deriv];norm_num [wave,w0];field_simp [hu.ne'] <;>ring
/-- Exact fundamental and third harmonic cubic sources. These
are the expansions of ω²∂θ(w∂θφ)=∂u(p∂uφ), with p=p0(1+ε²k),w=w0(1−ε²k),ω²=16+8ε²Ω. -/
def source1(Ω:ℝ):P:=C (4*Ω)*(1-X)-C 8*(1-X)*(k0-C (1/2)*k2)+(C 4*(1-X)^2*(k0+C (1/2)*k2)).derivative
def source3:P:= -C 12*(1-X)*k2+(C 2*(1-X)^2*k2).derivative
def f1:P:=C (-767/2520)+C (26/189)*X+C (107/756)*X^2+C (13/189)*X^3-C (11/216)*X^4+C (1/135)*X^5
def f3:P:=C (-7/60)+C (56/45)*X-C (21/5)*X^2+C (28/5)*X^3-C (467/180)*X^4+C (1/15)*X^5

theorem cubic_solution(u:ℝ):(wave 4 f1).eval u=(source1 (-13/63)).eval u∧(wave 12 f3).eval u=source3.eval u:=by
 constructor <;>norm_num [wave,fluxP,f1,f3,source1,source3,k0,k2,Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_add,Polynomial.derivative_pow] <;>ring
lemma center_fixed:f1.eval 1=0∧f3.eval 1=0:=by norm_num [f1,f3]

def primitive(Ω:ℝ):P:=C (4*Ω/3)*X^3-C (2/27)*X^9+C (5/9)*X^8-C (82/63)*X^7+C (2/3)*X^6+C (4/9)*X^5+C (-Ω-2/9)*X^4

theorem actual_secular_projection(Ω:ℝ):(∫u in (0:ℝ)..1,u^2*(source1 Ω).eval u)=Ω/3+13/189:=by
 have D(u:ℝ):HasDerivAt (fun x=>(primitive Ω).eval x) (u^2*(source1 Ω).eval u) u:=by
  convert (primitive Ω).hasDerivAt u using 1
  norm_num [primitive,source1,k0,k2,Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_add,Polynomial.derivative_pow] <;>ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u) (by apply Continuous.intervalIntegrable; exact (continuous_id.pow 2).mul (source1 Ω).continuous)]
 norm_num [primitive];ring

theorem frequency_read(Ω:ℝ):(∫u in (0:ℝ)..1,u^2*(source1 Ω).eval u)=0↔Ω= -13/63:=by rw [actual_secular_projection];constructor <;>intro h <;>linarith
#print axioms compact_constraint_jet
#print axioms genuine_time_mass
#print axioms metric_correction
#print axioms actual_weights
#print axioms actual_operator
#print axioms cubic_solution
#print axioms frequency_read
end AdS5CFT4.Protected.GlobalRealOscillon
