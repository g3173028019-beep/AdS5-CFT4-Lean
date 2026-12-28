import AdS5CFT4.Gauge.CCLPRadial
/-! Literal original Eq.(1) tangent metric at fixed r in nonrotating
Boyer–Lindquist chart. The two rotation labels are independent.
Angular sine-square parameter s and cosine-square 1−s encode the
true fixed-r chart θ. Separate radial block can degenerate at a horizon;
use actual tangent pullback for intrinsic horizon volume. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real
abbrev Ang:=Fin 4
def rho(a b x s:ℝ):ℝ:=x+a^2*(1-s)+b^2*s
def dTheta(a b s:ℝ):ℝ:=1-a^2*(1-s)-b^2*s
def nu(a b s:ℝ)(w:Ang→ℝ):ℝ:=b*s*w 2+a*(1-s)*w 3
def omega(a b s:ℝ)(w:Ang→ℝ):ℝ:=a*s*w 2/xi a+b*(1-s)*w 3/xi b
def electricForm(a b s:ℝ)(w:Ang→ℝ):ℝ:=dTheta a b s*w 0/(xi a*xi b)-omega a b s w
def shapeF(a b m q x s:ℝ):ℝ:=(2*m+2*a*b*q)*rho a b x s-q^2
def tangentMetric(a b m q x s:ℝ)(u v:Ang→ℝ):ℝ:=
    -dTheta a b s*(1+x)/(xi a*xi b)*u 0*v 0
    -q*dTheta a b s/(xi a*xi b*rho a b x s)*(nu a b s u*v 0+nu a b s v*u 0)
    +q/rho a b x s*(nu a b s u*omega a b s v+nu a b s v*omega a b s u)
    +shapeF a b m q x s/(rho a b x s)^2*electricForm a b s u*electricForm a b s v
    +rho a b x s/dTheta a b s*u 1*v 1
    +(x+a^2)/xi a*s*u 2*v 2+(x+b^2)/xi b*(1-s)*u 3*v 3
def unit(i:Ang):Ang→ℝ:=fun j=>if i=j then 1 else 0
def gcomp(a b m q x s:ℝ)(i j:Ang):ℝ:=tangentMetric a b m q x s (unit i) (unit j)
def spinK:Ang→ℝ:=![1,0,1,1]
def Aform(a b q x s:ℝ)(w:Ang→ℝ):ℝ:=sqrt 3*q/rho a b x s*electricForm a b s w
theorem rho_pos {a b x s:ℝ}(xp:0<x)(sp:0≤s)(su:s≤1):0<rho a b x s:=by
  unfold rho
  have C:0≤1-s:=by linarith
  positivity
theorem dtheta_pos {a b s:ℝ}(A:0<xi a)(B:0<xi b)(sp:0≤s)(su:s≤1):0<dTheta a b s:=by
  have E:dTheta a b s=xi a*(1-s)+xi b*s:=by unfold dTheta xi AdS5CFT4.SUSY.IndexHorizon.Xi;ring
  rw [E]
  by_cases S:s=0
  · simp [S,A]
  · have P:0<s:=lt_of_le_of_ne sp (Ne.symm S)
    have C:0≤1-s:=by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg A.le C) (mul_pos B P)
theorem tangent_symmetric(a b m q x s:ℝ)(u v:Ang→ℝ):
    tangentMetric a b m q x s u v=tangentMetric a b m q x s v u:=by unfold tangentMetric;ring
theorem actual_theta_block {a b m q x s:ℝ}:
    gcomp a b m q x s 1 1=rho a b x s/dTheta a b s∧
    ∀i:Ang,i≠1→gcomp a b m q x s 1 i=0:=by
  unfold gcomp tangentMetric nu omega electricForm
  constructor
  · norm_num [unit,omega,nu,electricForm]
  · intro i hi
    fin_cases i <;> (try contradiction) <;> norm_num [unit,omega,nu,electricForm]
theorem original_A_contraction {a b s:ℝ}(A:xi a≠0)(B:xi b≠0):
    electricForm a b s spinK=(1+a*(1-s)+b*s)/((1+a)*(1+b)):=by
  have Ap:1+a≠0:=by intro H;apply A;unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;linear_combination (1-a)*H
  have Bp:1+b≠0:=by intro H;apply B;unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;linear_combination (1-b)*H
  unfold electricForm omega dTheta spinK
  norm_num
  field_simp [A,B,Ap,Bp]
  unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi
  ring
def causalNumerator(a b q x s:ℝ):ℝ:=
    (1+a)*(1+b)*rho a b x s-q*(1+a*(1-s)+b*s)
theorem causal_form_actual {a b q x s:ℝ}(A:xi a≠0)(B:xi b≠0)(R:rho a b x s≠0):
    tangentMetric a b (q*(1+a+b)) q x s spinK spinK=
      -(causalNumerator a b q x s)^2/(((1+a)*(1+b)*rho a b x s)^2):=by
  have Ap:1+a≠0:=by intro H;apply A;unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;linear_combination (1-a)*H
  have Bp:1+b≠0:=by intro H;apply B;unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;linear_combination (1-b)*H
  unfold tangentMetric shapeF
  rw [original_A_contraction A B]
  unfold nu omega spinK dTheta causalNumerator
  norm_num
  field_simp [A,B,R,Ap,Bp]
  unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi rho
  ring
theorem actual_horizon_null {a b s:ℝ}(A:xi a≠0)(B:xi b≠0)(R:rho a b (h a b) s≠0):
    tangentMetric a b (mass a b) (charge a b) (h a b) s spinK spinK=0∧
    Aform a b (charge a b) (h a b) s spinK=sqrt 3:=by
  have D:causalNumerator a b (charge a b) (h a b) s=0:=by
    unfold causalNumerator rho charge h AdS5CFT4.SUSY.IndexHorizon.q0 AdS5CFT4.SUSY.IndexHorizon.rad2
    ring
  constructor
  · unfold mass AdS5CFT4.SUSY.IndexHorizon.m0
    rw [causal_form_actual A B R,D];simp
  · have Ap:1+a≠0:=by intro H;apply A;unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;linear_combination (1-a)*H
    have Bp:1+b≠0:=by intro H;apply B;unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi;linear_combination (1-b)*H
    unfold Aform
    rw [original_A_contraction A B]
    field_simp [R,Ap,Bp]
    unfold causalNumerator at D
    linear_combination -D
#print axioms causal_form_actual
#print axioms actual_horizon_null
end AdS5CFT4.Gauge.CCLP
