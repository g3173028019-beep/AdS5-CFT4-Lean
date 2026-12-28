import AdS5CFT4.Gauge.RMaxwellDC
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # A horizon-regular EF chart for the exact Maxwell optical equation
The singular Schwarzschild power cancels against the EF time shift.
Its entirely regular remainder is the exponential of the same radial
log/arctan profile determined independently in the DC field calculation.
The compact coordinate is x=H/r, z=2x²/(1+x²), boundary z=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics
open Complex Set Filter Polynomial
open scoped Topology Polynomial

def zc (x:ℂ):=2*x^2/(1+x^2)
def zd (x:ℂ):=4*x/(1+x^2)^2
def zdd (x:ℂ):=4*(1-3*x^2)/(1+x^2)^3
def v (l x:ℂ):=l/((1+x)*(1+x^2))
def vd (l x:ℂ):= -l*(1+2*x+3*x^2)/((1+x)^2*(1+x^2)^2)
def efactor (l:ℂ) (x:ℝ):=Complex.exp (l*(RCurrent.dcB 1 1 (-1) x:ℂ))
private theorem nz2 (x:ℝ):1+(x:ℂ)^2≠0:=by exact_mod_cast (show 1+x^2≠0 by positivity)
private theorem nz1 {x:ℝ} (p:0≤x):1+(x:ℂ)≠0:=by exact_mod_cast (show 1+x≠0 by linarith)
private theorem idC (x:ℝ):HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 x:=(hasDerivAt_id' x).ofReal_comp

theorem z_der (x:ℝ):HasDerivAt (fun t:ℝ=>zc t) (zd x) x ∧ HasDerivAt (fun t:ℝ=>zd t) (zdd x) x:=by
  have X:=idC x
  have b:=(X.pow 2).const_add 1
  constructor
  · apply (((X.pow 2).const_mul (2:ℂ)).fun_div b (nz2 x)).congr_deriv
    unfold zd;simp;field_simp [nz2 x];ring
  · apply ((X.const_mul (4:ℂ)).fun_div (b.pow 2) (pow_ne_zero 2 (nz2 x))).congr_deriv
    unfold zdd;simp;field_simp [nz2 x];ring

theorem v_der (l:ℂ) {x:ℝ} (p:0≤x):HasDerivAt (fun t:ℝ=>v l t) (vd l x) x:=by
  have X:=idC x
  apply ((hasDerivAt_const x l).fun_div ((X.const_add 1).mul ((X.pow 2).const_add 1)) (mul_ne_zero (nz1 p) (nz2 x))).congr_deriv
  unfold vd;simp;field_simp [nz1 p,nz2 x];ring

theorem exp_der (l:ℂ) {x:ℝ} (p:0≤x):HasDerivAt (efactor l) (v l x*efactor l x) x := by
  have d:=(RCurrent.dcB_d 1 1 (-1) p).ofReal_comp
  apply (d.const_mul l).cexp.congr_deriv
  unfold v efactor;push_cast;simp;field_simp [nz1 p,nz2 x]

def j0 (x P:ℂ):=zc x*P
def j1 (l x P F:ℂ):=v l x*j0 x P+zd x*(P+zc x*F)
def j2 (l x P F D:ℂ):=(v l x^2+vd l x)*j0 x P+(2*v l x*zd x+zdd x)*(P+zc x*F)+zd x^2*(2*F+zc x*D)
def ode (l x A B D:ℂ):=x*(1-x^4)*D+(-1-3*x^4-2*l*x)*B+l*A

/-- Exact coordinate-and-phase intertwiner between the physical EF ODE
and Gauss' equation. The second term is the frequency quantization defect;
it is not silently set to zero in defining the differential operator. -/
theorem transform {x:ℂ} (n1:1+x≠0) (n2:1+x^2≠0) (b n P F D:ℂ):
    let l:=2*(b-n)
    ode l x (j0 x P) (j1 l x P F) (j2 l x P F D)=
      (16*x^3/(1+x^2)^2)*(zc x*(1-zc x)*D+(2-(3-n+b)*(zc x))*F+(n-1)*(1+b)*P)
      -(8*x^3/(1+x^2)^2)*(b^2+n^2)*P := by
  dsimp only;unfold ode j1 j2 j0 v vd zc zd zdd
  field_simp [n1,n2];ring

def mode (P:ℂ[X]) (l:ℂ) (x:ℝ):=efactor l x*j0 x (P.eval (zc x))
def first (P:ℂ[X]) (l:ℂ) (x:ℝ):=efactor l x*j1 l x (P.eval (zc x)) (P.derivative.eval (zc x))
def second (P:ℂ[X]) (l:ℂ) (x:ℝ):=efactor l x*j2 l x (P.eval (zc x)) (P.derivative.eval (zc x)) (P.derivative.derivative.eval (zc x))

private theorem eval_d (P:ℂ[X]) (x:ℝ):
    HasDerivAt (fun t:ℝ=>P.eval (zc t)) (P.derivative.eval (zc x)*zd x) x:=
  (P.hasDerivAt (zc x)).comp (h:=fun t:ℝ=>zc t) x (z_der x).1
theorem mode_jet (P:ℂ[X]) (l:ℂ) {x:ℝ} (p:0≤x):
    HasDerivAt (mode P l) (first P l x) x ∧ HasDerivAt (first P l) (second P l x) x:=by
  have e:=exp_der l p
  obtain ⟨d,dd⟩:=z_der x
  have A:=d.mul (eval_d P x)
  have B:=(eval_d P x).add (d.mul (eval_d P.derivative x))
  constructor
  · apply (e.mul A).congr_deriv;unfold first j1 j0;simp only [Pi.mul_apply,Pi.add_apply];ring
  · apply (e.mul (((v_der l p).mul A).add (dd.mul B))).congr_deriv
    unfold second j2 j0;simp only [Pi.mul_apply,Pi.add_apply];ring

#print axioms transform
#print axioms mode_jet
end AdS5CFT4.Gauge.ROptics
