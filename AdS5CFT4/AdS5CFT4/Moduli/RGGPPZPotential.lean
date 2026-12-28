import AdS5CFT4.Moduli.RGWallEinstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! GPPZ mass-deformation truncation with the inactive condensate
scalar set to zero. Canonical mostly-plus R−(∂φ)²/2−V normalization
(U=4W in L=1 convention); the input potential is that of the specified
five-dimensional consistent sector, not a proof of full 10d uplift.
See Girardello et al., hep-th/9909047, and canonical U in hep-th/0105270. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ
open Real Filter Set
open scoped Topology BigOperators
def U(L x:ℝ):ℝ:= -3/L*(1+cosh (x/sqrt 3))
def U1(L x:ℝ):ℝ:= -sqrt 3/L*sinh (x/sqrt 3)
def U2(L x:ℝ):ℝ:= -1/L*cosh (x/sqrt 3)
theorem U_jet {L:ℝ}(Lp:0<L)(x:ℝ):HasDerivAt (U L) (U1 L x) x:=by
  have sp:0<sqrt (3:ℝ):=by positivity
  have ss:(sqrt (3:ℝ))^2=3:=by norm_num
  apply (((((hasDerivAt_id x).div_const (sqrt 3)).cosh).const_add 1).const_mul (-3/L)).congr_deriv
  unfold U1;simp only [id_eq];field_simp [Lp.ne',sp.ne'] <;>linear_combination sinh (x/sqrt 3)*ss
theorem U1_jet {L:ℝ}(Lp:0<L)(x:ℝ):HasDerivAt (U1 L) (U2 L x) x:=by
  have sp:0<sqrt (3:ℝ):=by positivity
  apply ((((hasDerivAt_id x).div_const (sqrt 3)).sinh).const_mul (-sqrt 3/L)).congr_deriv
  unfold U2;simp only [id_eq];field_simp [Lp.ne',sp.ne'] <;>ring
def V(L x:ℝ):ℝ:=1/2*U1 L x^2-U L x^2/3
def V1(L x:ℝ):ℝ:=U1 L x*U2 L x-2/3*(U L x*U1 L x)
theorem V_jet {L:ℝ}(Lp:0<L)(x:ℝ):HasDerivAt (V L) (V1 L x) x:=by
  have d:=(((U1_jet Lp x).pow 2).const_mul (1/2)).sub (((U_jet Lp x).pow 2).div_const 3)
  apply d.congr_deriv;unfold V1;ring
theorem V1_zero {L:ℝ}:V1 L 0=0:=by simp [V1,U1]
theorem V_zero {L:ℝ}(Lp:0<L):V L 0= -12/L^2:=by simp [V,U,U1];ring
theorem scalar_mass {L:ℝ}(Lp:0<L):HasDerivAt (V1 L) (-3/L^2) 0:=by
  have d2:HasDerivAt (U2 L) 0 0:=by
    unfold U2
    simpa using ((((hasDerivAt_id (0:ℝ)).div_const (sqrt 3)).cosh).const_mul (-1/L))
  have d:=((U1_jet Lp 0).mul d2).sub (((U_jet Lp 0).mul (U1_jet Lp 0)).const_mul (2/3))
  unfold V1
  apply d.congr_deriv
  simp [U,U1,U2];ring
theorem actual_UV_indices {L:ℝ}(Lp:0<L)(Δ:ℝ):
    Δ*(Δ-4)=(-3/L^2)*L^2 ↔ Δ=1∨Δ=3:=by
  have e:(-3/L^2)*L^2= -3:=by field_simp [Lp.ne']
  rw [e]
  constructor
  · intro h
    have k:(Δ-1)*(Δ-3)=0:=by linear_combination h
    simpa [sub_eq_zero] using mul_eq_zero.mp k
  · rintro (rfl|rfl) <;>norm_num
/-- Actual scalar kinetic Euler operator derived from the metric
volume factor e^{4A}; scalar action normalization is canonical. -/
def scalarDivergence(A P:ℝ→ℝ)(u:ℝ):ℝ:=deriv (fun t=>exp (4*A t)*P t) u/exp (4*A u)
theorem measured_scalar_operator {A P:ℝ→ℝ}{u d pp:ℝ}(hA:HasDerivAt A d u)(hP:HasDerivAt P pp u):
    scalarDivergence A P u=pp+4*d*P u:=by
  rw [scalarDivergence,(((hA.const_mul 4).exp).fun_mul hP).deriv]
  field_simp [exp_ne_zero] <;>ring
theorem superpotential_Einstein {L:ℝ}(Lp:0<L)(x d dd p:ℝ)
    (dB:d= -U L x/6)(pB:p=U1 L x)(ddB:dd= -p^2/6):
    dd= -kinetic (![p]:Fin 1→ℝ)/6 ∧ d^2=kinetic (![p]:Fin 1→ℝ)/24-V L x/12:=by
  simp [kinetic]
  constructor
  · exact ddB
  · rw [dB,pB];unfold V;ring
theorem superpotential_scalar {L:ℝ}(Lp:0<L)(x d p pp:ℝ)
    (dB:d= -U L x/6)(pB:p=U1 L x)(ppB:pp=U2 L x*p):
    pp+4*d*p=V1 L x:=by rw [ppB,dB,pB];unfold V1;ring
#print axioms V_jet
#print axioms scalar_mass
#print axioms actual_UV_indices
#print axioms measured_scalar_operator
end AdS5CFT4.Moduli.RGWall.GPPZ
