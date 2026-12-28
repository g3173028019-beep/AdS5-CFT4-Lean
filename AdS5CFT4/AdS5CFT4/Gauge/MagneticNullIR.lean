import AdS5CFT4.Gauge.MagneticNullEquations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Explicit exact charged null IR solution: P=e^(2Aρ), W constant,
E=e0 e^(μρ), h=h0+h1 e^(−2Aρ)−C e^((2μ−2A)ρ).
Here A=√3/L, μ=2B/(√3 W)=4/L for the physical equal-R magnetic
branch. Positive μ>A avoids the resonant logarithmic branch. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real

def kappa (A mu:ℝ):ℝ:=2*(mu-A)
def cost (A mu e0:ℝ):ℝ:=e0^2/(kappa A mu*(kappa A mu+2*A))
def P0 (A rho:ℝ):ℝ:=exp (2*A*rho)
def E0 (mu e0 rho:ℝ):ℝ:=e0*exp (mu*rho)
def h0 (A mu e0 c0 c1 rho:ℝ):ℝ:=
  c0+c1*exp (-2*A*rho)-cost A mu e0*exp (kappa A mu*rho)
def h1 (A mu e0 c1 rho:ℝ):ℝ:=
  -2*A*c1*exp (-2*A*rho)-cost A mu e0*kappa A mu*exp (kappa A mu*rho)
def h2 (A mu e0 c1 rho:ℝ):ℝ:=
  (-2*A)^2*c1*exp (-2*A*rho)-cost A mu e0*(kappa A mu)^2*exp (kappa A mu*rho)

theorem exp_jet (m r:ℝ):HasDerivAt (fun t=>exp (m*t)) (m*exp (m*r)) r:=by
  apply ((hasDerivAt_id r).const_mul m).exp.congr_deriv
  simp
  ring

theorem P0_jet (A r:ℝ):HasDerivAt (P0 A) (2*A*P0 A r) r:=exp_jet (2*A) r

theorem h0_jet (A mu e0 c0 c1 r:ℝ) :
    HasDerivAt (h0 A mu e0 c0 c1) (h1 A mu e0 c1 r) r:=by
  have D:=(((exp_jet (-2*A) r).const_mul c1).const_add c0).sub
    ((exp_jet (kappa A mu) r).const_mul (cost A mu e0))
  apply D.congr_deriv
  unfold h1
  ring

theorem h1_jet (A mu e0 c1 r:ℝ) :
    HasDerivAt (h1 A mu e0 c1) (h2 A mu e0 c1 r) r:=by
  have D:=((exp_jet (-2*A) r).const_mul (-2*A*c1)).sub
    ((exp_jet (kappa A mu) r).const_mul (cost A mu e0*kappa A mu))
  apply D.congr_deriv
  unfold h2
  ring

def solution (A mu W e0 c0 c1:ℝ) (hw:0<W):Fields where
  p:=P0 A
  w:=fun _=>W
  h:=h0 A mu e0 c0 c1
  A:=fun _=>A
  V:=fun _=>0
  d:=h1 A mu e0 c1
  a:=fun _=>0
  b:=fun _=>0
  dd:=h2 A mu e0 c1
  hp:=fun _=>exp_pos _
  hw:=fun _=>hw
  dp:=P0_jet A
  dw:=fun r=>by simpa using hasDerivAt_const r W
  dh:=h0_jet A mu e0 c0 c1
  dA:=fun r=>hasDerivAt_const r A
  dV:=fun r=>hasDerivAt_const r 0
  dD:=h1_jet A mu e0 c1

theorem physical_constants {L B:ℝ} (hL:0<L) (hB:0<B) :
    let A:=sqrt 3/L
    let W:=L*B/(2*sqrt 3)
    let mu:=2*B/(sqrt 3*W)
    BaseEq L B W A 0 0 0 ∧ 0<A ∧ 0<W ∧ mu=4/L ∧ A<mu:=by
  dsimp
  have s:0<sqrt (3:ℝ):=by positivity
  have sq:=sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have h4:sqrt (3:ℝ)<4:=by nlinarith
  have Wp:0<L*B/(2*sqrt 3):=by positivity
  have A2:(sqrt 3/L)^2=3/L^2:=by rw [div_pow,sq]
  have Brel:B/(L*B/(2*sqrt 3))=2*sqrt 3/L:=by field_simp [hL.ne',hB.ne',s.ne']
  have B2:(B/(L*B/(2*sqrt 3)))^2=12/L^2:=by rw [Brel,div_pow,mul_pow,sq];ring
  have m:2*B/(sqrt 3*(L*B/(2*sqrt 3)))=4/L:=by field_simp [hL.ne',hB.ne',s.ne'];norm_num
  refine ⟨?_,by positivity,Wp,m,?_⟩
  · unfold BaseEq EA EV
    rw [B2,A2]
    norm_num
    ring_nf
    simp only [sq]
    norm_num <;> ring
  · rw [m]
    exact div_lt_div_of_pos_right h4 hL

theorem cost_positive {A mu e0:ℝ} (hA:0<A) (hm:A<mu) (he:e0≠0) :
    0<cost A mu e0:=by
  unfold cost kappa
  have h:0<mu-A:=by linarith
  positivity

theorem actual_null_eq {A mu:ℝ} (hA:0<A) (hm:A<mu) (e0 c1 rho:ℝ) :
    NullEq (P0 A rho) A 0 (h1 A mu e0 c1 rho) (h2 A mu e0 c1 rho) (E0 mu e0 rho):=by
  have hp:0<kappa A mu:=by unfold kappa;linarith
  have hp2:0<kappa A mu+2*A:=by positivity
  have J:h2 A mu e0 c1 rho+2*A*h1 A mu e0 c1 rho=
      -e0^2*exp (kappa A mu*rho):=by
    unfold h2 h1 cost
    field_simp [hp.ne',hp2.ne']
    ring
  unfold NullEq nullD
  simp only [add_zero]
  rw [J]
  unfold P0 E0
  rw [mul_pow,←exp_natCast_mul,show ((2:ℕ):ℝ)*(mu*rho)=(2*A*rho)+(kappa A mu*rho) by unfold kappa;ring,exp_add]
  ring

theorem actual_EMCS_solution {L B A mu W:ℝ} (hA:0<A) (hm:A<mu) (hw:0<W)
    (base:BaseEq L B W A 0 0 0) (mass:mu=2*B/(sqrt 3*W))
    (e0 c0 c1 rho:ℝ) :
    Einstein (solution A mu W e0 c0 c1 hw) L B (E0 mu e0 rho) rho ∧
    Maxwell (solution A mu W e0 c0 c1 hw) B (E0 mu e0) rho := by
  constructor
  · rw [original_Einstein]
    exact ⟨base,actual_null_eq hA hm e0 c1 rho⟩
  · rw [original_Maxwell]
    change deriv (fun t=>W*E0 mu e0 t) rho=2*B/sqrt 3*E0 mu e0 rho
    have H:=(((exp_jet mu rho).const_mul e0).const_mul W).deriv
    unfold E0
    rw [H,mass]
    field_simp

#print axioms h0_jet
#print axioms actual_null_eq
#print axioms actual_EMCS_solution
end AdS5CFT4.Gauge.MagneticNull
