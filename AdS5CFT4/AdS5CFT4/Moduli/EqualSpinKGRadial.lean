import AdS5CFT4.Moduli.EqualSpinKGMetric
import AdS5CFT4.Moduli.EqualSpinKGAngular
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
/-! Real-frequency separated scalar KG operator on the classical
equal-spin vacuum black hole. Literal inverse time/fiber phase
contraction, true angular directional traces and radial divergence
give the real radial potential, including the local frame-dragging
shift ω−q Ω(r)L. The conserved radial current applies to ANY
exterior Cauchy solution of this separated equation, without
assuming radial completeness or existence of an unstable mode. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualSpin
open Complex Real Filter Set Finset
open scoped BigOperators Topology ComplexConjugate

def potential(u w x ω q m:ℝ)(l:ℕ):ℝ:=
  squashing u w x/lapse u w x*(ω-dragging u w x*q)^2-
    ((l:ℝ)*(l+2)-q^2+q^2/squashing u w x)/x-m
/-- m is the dimensionless bulk mass-squared M²L². The horizontal
eigenvalue is independently determined by actual_angular_wave_term,
the nonzero Hopf charge by actual_hopf_second. -/
def actualPotential(L u w x ω q m:ℝ)(l:ℕ):ℝ:=
  -L^2*(∑i:Fin 5,∑j:Fin 5,phaseCovector L ω q i*inverseMatrix L u w x i j*phaseCovector L ω q j)
    -((l:ℝ)*(l+2)-q^2)/x-m
theorem actual_KG_potential {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)(ω q m:ℝ)(l:ℕ):
    actualPotential L u w x ω q m l=potential u w x ω q m l:=by
  unfold actualPotential
  rw [actual_phase_norm lp up d hx]
  unfold potential
  have xp:=lt_trans up hx
  field_simp [lp.ne',xp.ne',(squashing_positive up d (x:=x)).ne',(exterior_positive up d hx).ne']
  <;>ring

def weightedFlux(u w:ℝ)(R:ℝ→ℂ)(x:ℝ):ℂ:=((x^2*lapse u w x:ℝ):ℂ)*deriv R x
def actualWeightedFlux(L u w:ℝ)(R:ℝ→ℂ)(x:ℝ):ℂ:=
  ((volumeDensity L x*inverseMatrix L u w x 1 1:ℝ):ℂ)*deriv R x
theorem actual_radial_divergence {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (R:ℝ→ℂ)(Jp:ℂ)(hJ:HasDerivAt (weightedFlux u w R) Jp x):
    (L^2/volumeDensity L x:ℝ)*deriv (actualWeightedFlux L u w R) x=(4/x:ℝ)*Jp:=by
  have e:actualWeightedFlux L u w R=ᶠ[𝓝 x] fun y=>(2*L^2:ℝ)*weightedFlux u w R y:=by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    unfold actualWeightedFlux weightedFlux
    rw [actual_radial_current_weight lp up d hy]
    push_cast
    ring
  have D:=((hJ.const_mul ((2*L^2:ℝ):ℂ)).congr_of_eventuallyEq e)
  rw [D.deriv]
  unfold volumeDensity
  push_cast
  have Lc:(L:ℂ)≠0:=by exact_mod_cast lp.ne'
  have xc:(x:ℂ)≠0:=by exact_mod_cast (lt_trans up hx).ne'
  field_simp [Lc,xc]
  <;>ring

/-- Actual radial equation after multiplying the five-dimensional
wave equation by L². -/
def radialKG(u w ω q m:ℝ)(l:ℕ)(R:ℝ→ℂ)(x:ℝ):ℂ:=
  (4/x:ℝ)*deriv (weightedFlux u w R) x+(potential u w x ω q m l:ℂ)*R x
def actualSeparatedKG(L u w ω q m:ℝ)(l:ℕ)(R:ℝ→ℂ)(x:ℝ):ℂ:=
  (L^2/volumeDensity L x:ℝ)*deriv (actualWeightedFlux L u w R) x+
    (actualPotential L u w x ω q m l:ℂ)*R x
theorem physical_radial_equation {L u w x:ℝ}(lp:0<L)(up:0<u)(d:0<nonext u w)(hx:u<x)
    (ω q m:ℝ)(l:ℕ)(R:ℝ→ℂ)(Jp:ℂ)(hJ:HasDerivAt (weightedFlux u w R) Jp x):
    actualSeparatedKG L u w ω q m l R x=radialKG u w ω q m l R x:=by
  unfold actualSeparatedKG radialKG
  rw [actual_radial_divergence lp up d hx R Jp hJ,actual_KG_potential lp up d hx,hJ.deriv]

def radialCurrent(u w:ℝ)(R:ℝ→ℂ)(x:ℝ):ℝ:=(star (R x)*weightedFlux u w R x).im
theorem physical_current_derivative {u w x:ℝ}(xp:0<x)(ω q m:ℝ)(l:ℕ)(R:ℝ→ℂ)(r' J':ℂ)
    (hR:HasDerivAt R r' x)(hJ:HasDerivAt (weightedFlux u w R) J' x)(E:radialKG u w ω q m l R x=0):
    HasDerivAt (radialCurrent u w R) 0 x:=by
  have h:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hR.star.fun_mul hJ)
  apply h.congr_deriv
  have eq:J'=-(x/4*potential u w x ω q m l:ℝ)*R x:=by
    unfold radialKG at E
    rw [hJ.deriv] at E
    push_cast at E ⊢
    have xc:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
    field_simp [xc] at E ⊢
    linear_combination E
  unfold weightedFlux
  rw [hR.deriv,eq]
  have z:((x:ℂ)^2).im=0:=by rw [pow_two,Complex.mul_im,Complex.ofReal_im];ring
  simp [Complex.star_def,Complex.mul_im,Complex.mul_re,Complex.imCLM_apply,z]
  ring

structure ExteriorMode(u w ω q m:ℝ)(l:ℕ) where
  field:ℝ→ℂ
  fieldDiff:∀x>u,DifferentiableAt ℝ field x
  fluxDiff:∀x>u,DifferentiableAt ℝ (weightedFlux u w field) x
  equation:∀x>u,radialKG u w ω q m l field x=0

theorem conserved_current {u w ω q m:ℝ}{l:ℕ}(up:0<u)(R:ExteriorMode u w ω q m l){x y:ℝ}(hx:u<x)(hy:u<y):
    radialCurrent u w R.field x=radialCurrent u w R.field y:=by
  have h(t:ℝ)(ht:u<t):HasDerivAt (radialCurrent u w R.field) 0 t:=
    physical_current_derivative (lt_trans up ht) ω q m l R.field _ _
      (R.fieldDiff t ht).hasDerivAt (R.fluxDiff t ht).hasDerivAt (R.equation t ht)
  have eq:EqOn (radialCurrent u w R.field) (fun _=>radialCurrent u w R.field y) (Ioi u):=
    isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
      (fun t ht=>(h t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
      (fun t ht=>by rw [(h t ht).deriv,deriv_const]) hy rfl
  exact eq hx

#print axioms actual_KG_potential
#print axioms physical_radial_equation
#print axioms physical_current_derivative
#print axioms conserved_current
end AdS5CFT4.Moduli.EqualSpin
