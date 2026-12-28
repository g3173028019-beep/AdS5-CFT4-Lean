import AdS5CFT4.Moduli.RGWallGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Standard canonical five-dimensional Einstein-scalar action
R − 1/2 Σ(∂φ)^2 − V, normalized by 1/(16πG). The stress and trace
are actual coordinate contractions on the domain wall. The c-function
is not postulated monotonic; its derivative follows from Einstein's
equations. Positive radial direction means toward the UV. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall
open Real Filter Set Ix
open scoped Topology BigOperators
def scalarCurv(A:ℝ→ℝ)(u:ℝ):ℝ:=
  sum5 fun a=>sum5 fun b=>inverse (A u) a b*ricci A u a b
theorem trace_row(A d dd:ℝ)(a:Ix):
    sum5 (fun j=>inverse A a j*ricciComp A d dd a j)=
      (match a with |r=> -4*(dd+d^2)|b _=> -(dd+4*d^2)):=by
  cases a <;> simp [sum5,inverse,ricciComp,ite_mul,mul_ite]
  rename_i i
  have e:exp (-2*A)*exp (2*A)=1:=by rw [←exp_add,show -2*A+2*A=0 by ring,exp_zero]
  calc _=(eta i*eta i)*(exp (-2*A)*exp (2*A))*(-(dd+4*d^2)):=by ring
    _=_:=by rw [eta_sq,e];ring
theorem actual_scalar_curvature {A D:ℝ→ℝ}{u dd:ℝ}
    (h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)(hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u):
    scalarCurv A u= -8*dd-20*D u^2:=by
  unfold scalarCurv
  simp_rw [actual_ricci h hu hD,trace_row]
  simp [sum5];ring
def kinetic {n:ℕ}(p:Fin n→ℝ):ℝ:=∑i,p i^2
def gradient(t:ℝ)(a:Ix):ℝ:=if a=r then t else 0
theorem actual_kinetic {n:ℕ}(A:ℝ)(p:Fin n→ℝ):
    (∑i:Fin n,sum5 (fun a=>sum5 (fun b=>inverse A a b*gradient (p i) a*gradient (p i) b)))=kinetic p:=by
  simp [kinetic,sum5,gradient,inverse,pow_two]
def stress {n:ℕ}(A V:ℝ)(p:Fin n→ℝ)(a b:Ix):ℝ:=
  (∑i,gradient (p i) a*gradient (p i) b)-metric A a b*(kinetic p/2+V)
theorem stress_components {n:ℕ}(A V:ℝ)(p:Fin n→ℝ)(a c:Ix):
    stress A V p a c=(if a=r∧c=r then kinetic p else 0)-metric A a c*(kinetic p/2+V):=by
  cases a <;>cases c <;>simp [stress,kinetic,gradient,pow_two]
def einstein(A:ℝ→ℝ)(u:ℝ)(a c:Ix):ℝ:=ricci A u a c-metric (A u) a c*scalarCurv A u/2
def satisfies {n:ℕ}(A:ℝ→ℝ)(u V:ℝ)(p:Fin n→ℝ):Prop:=
  ∀a c,einstein A u a c=stress (A u) V p a c/2
theorem true_reduced_equations {n:ℕ}{A D:ℝ→ℝ}{u dd V:ℝ}(p:Fin n→ℝ)
    (h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)(hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u):
    satisfies A u V p ↔ dd= -kinetic p/6 ∧ D u^2=kinetic p/24-V/12:=by
  unfold satisfies einstein
  simp_rw [actual_ricci h hu hD,actual_scalar_curvature h hu hD,stress_components]
  constructor
  · intro e
    have rE:=e r r
    have bE:=e (b 0) (b 0)
    simp [metric,ricciComp,eta] at rE bE
    have x:(3*dd+6*D u^2+kinetic p/4+V/2)*exp (2*A u)=0:=by linear_combination -bE
    have bx:3*dd+6*D u^2+kinetic p/4+V/2=0:=(mul_eq_zero.mp x).resolve_right (exp_ne_zero _)
    constructor <;>linarith only [rE,bx]
  · rintro ⟨ddE,DE⟩ a c
    cases a <;>cases c <;>simp [metric,ricciComp]
    · linarith only [ddE,DE]
    · split_ifs with hh
      · linear_combination (eta _*exp (2*A u))*(3*ddE+6*DE)
      · ring
def cfun(G d:ℝ):ℝ:=(π/(8*G))/d^3
theorem c_derivative {n:ℕ}{G u dd:ℝ}{D:ℝ→ℝ}(Gpos:0<G)(dpos:0<D u)(p:Fin n→ℝ)
    (hD:HasDerivAt D dd u)(ddE:dd= -kinetic p/6):
    HasDerivAt (fun t=>cfun G (D t)) (π*kinetic p/(16*G*(D u)^4)) u:=by
  apply ((hasDerivAt_const u (π/(8*G))).div (hD.pow 3) (pow_ne_zero _ dpos.ne')).congr_deriv
  rw [ddE];simp only [Pi.pow_apply];field_simp [Gpos.ne',dpos.ne'] <;>ring
theorem c_from_einstein {n:ℕ}{A D:ℝ→ℝ}{G u dd V:ℝ}(Gpos:0<G)(dpos:0<D u)(p:Fin n→ℝ)
    (h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)(hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u)
    (eq:satisfies A u V p):
    0≤deriv (fun t=>cfun G (D t)) u ∧
    (deriv (fun t=>cfun G (D t)) u=0 ↔ ∀i,p i=0):=by
  rw [(c_derivative Gpos dpos p hD ((true_reduced_equations p h hu hD).mp eq).1).deriv]
  have K:0≤kinetic p:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  constructor
  · positivity
  · rw [div_eq_zero_iff,mul_eq_zero]
    simp only [pi_ne_zero,false_or,ne_of_gt (show 0<16*G*(D u)^4 by positivity),or_false]
    unfold kinetic
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)]
    simp
theorem c_monotone {n:ℕ}{A D:ℝ→ℝ}{G l r:ℝ}(Gp:0<G)(DD V:ℝ→ℝ)(P:ℝ→Fin n→ℝ)
    (dpos:∀u∈Icc l r,0<D u)(hD:∀u∈Icc l r,HasDerivAt D (DD u) u)
    (hA:∀u∈Icc l r,∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)
    (hu:∀u∈Icc l r,HasDerivAt A (D u) u)(eq:∀u∈Icc l r,satisfies A u (V u) (P u)):
    MonotoneOn (fun u=>cfun G (D u)) (Icc l r):=by
  have d(u:ℝ)(he:u∈Icc l r):HasDerivAt (fun x=>cfun G (D x)) (π*kinetic (P u)/(16*G*(D u)^4)) u:=
    c_derivative Gp (dpos u he) (P u) (hD u he) ((true_reduced_equations (P u) (hA u he) (hu u he) (hD u he)).mp (eq u he)).1
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun u he=>(d u he).continuousAt.continuousWithinAt
  · exact fun u he=>(d u (interior_subset he)).differentiableAt.differentiableWithinAt
  · intro u he
    exact (c_from_einstein Gp (dpos u (interior_subset he)) (P u) (hA u (interior_subset he)) (hu u (interior_subset he)) (hD u (interior_subset he)) (eq u (interior_subset he))).1
theorem fixed_point_c {G L:ℝ}(Lpos:0<L):
    cfun G (1/L)=π*L^3/(8*G):=by simp [cfun,div_eq_mul_inv,inv_pow];ring
#print axioms actual_scalar_curvature
#print axioms true_reduced_equations
#print axioms c_from_einstein
#print axioms c_monotone
end AdS5CFT4.Moduli.RGWall
