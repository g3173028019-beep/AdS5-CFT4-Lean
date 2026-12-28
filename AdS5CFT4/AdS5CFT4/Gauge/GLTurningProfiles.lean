import AdS5CFT4.Gauge.GLTurningTensor
import AdS5CFT4.Gauge.GLTTTrialDensity
/-! Closed regular TT representatives of the turning tangent
at L²=2H², with unit variation of the Schwarzschild mass
parameter. The radial denominator D=r⁴(r²+3H²) never vanishes
in the exterior; the two genuine derivatives are provided for
the original second-order tensor operator. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Global

def denom(H u:ℝ):ℝ:=u^6+3*H^2*u^4
def denom1(H u:ℝ):ℝ:=6*u^5+12*H^2*u^3
def denom2(H u:ℝ):ℝ:=30*u^4+36*H^2*u^2
def Q(H u:ℝ):ℝ:= -3*H^4/denom H u
def Qd(H u:ℝ):ℝ:=3*H^4*denom1 H u/(denom H u)^2
def Qdd(H u:ℝ):ℝ:=
  3*H^4*denom2 H u/(denom H u)^2-6*H^4*(denom1 H u)^2/(denom H u)^3
def A(H u:ℝ):ℝ:=H^2/(2*u^4)
def Ad(H u:ℝ):ℝ:= -2*H^2/u^5
def Add(H u:ℝ):ℝ:=10*H^2/u^6
def T(H u:ℝ):ℝ:= -Q H u-3*A H u
def Td(H u:ℝ):ℝ:= -Qd H u-3*Ad H u
def Tdd(H u:ℝ):ℝ:= -Qdd H u-3*Add H u

theorem denom_pos(H:ℝ){u:ℝ}(up:0<u):0<denom H u:=by unfold denom;positivity

theorem denom_jet(H u:ℝ):HasDerivAt (denom H) (denom1 H u) u:=by
  unfold denom denom1
  apply ((((hasDerivAt_id' u).pow 6).add (((hasDerivAt_id' u).pow 4).const_mul (3*H^2)))).congr_deriv
  simp;ring
theorem denom_second(H u:ℝ):HasDerivAt (denom1 H) (denom2 H u) u:=by
  unfold denom1 denom2
  apply (((hasDerivAt_id' u).pow 5).const_mul 6|>.add (((hasDerivAt_id' u).pow 3).const_mul (12*H^2))).congr_deriv
  simp;ring

theorem Q_jet(H:ℝ){u:ℝ}(up:0<u):HasDerivAt (Q H) (Qd H u) u:=by
  unfold Q Qd
  apply ((hasDerivAt_const u (-3*H^4)).div (denom_jet H u) (denom_pos H up).ne').congr_deriv
  ring

theorem Q_second(H:ℝ){u:ℝ}(up:0<u):HasDerivAt (Qd H) (Qdd H u) u:=by
  unfold Qd Qdd
  apply ((((denom_second H u).const_mul (3*H^4)).div ((denom_jet H u).pow 2)
    (pow_ne_zero _ (denom_pos H up).ne'))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [(denom_pos H up).ne'];ring

theorem A_jet(H:ℝ){u:ℝ}(up:0<u):HasDerivAt (A H) (Ad H u) u:=by
  unfold A Ad
  apply ((hasDerivAt_const u (H^2)).div (((hasDerivAt_id' u).pow 4).const_mul 2)
    (by change 2*u^4≠0;positivity)).congr_deriv
  simp only [Pi.pow_apply,id_eq]
  field_simp [up.ne'];ring

theorem A_second(H:ℝ){u:ℝ}(up:0<u):HasDerivAt (Ad H) (Add H u) u:=by
  unfold Ad Add
  apply ((hasDerivAt_const u (-2*H^2)).div ((hasDerivAt_id' u).pow 5)
    (pow_ne_zero _ up.ne')).congr_deriv
  simp only [Pi.pow_apply,id_eq]
  field_simp [up.ne'];ring

theorem T_jet(H:ℝ){u:ℝ}(up:0<u):HasDerivAt (T H) (Td H u) u:=
  ((Q_jet H up).neg.sub ((A_jet H up).const_mul 3))
theorem T_second(H:ℝ){u:ℝ}(up:0<u):HasDerivAt (Td H) (Tdd H u) u:=
  ((Q_second H up).neg.sub ((A_second H up).const_mul 3))

theorem T_closed(H:ℝ){u:ℝ}(up:0<u):
    T H u= -(3*H^2*(u^2+H^2))/(2*u^4*(u^2+3*H^2)):=by
  have D:=denom_pos H up
  unfold T Q A denom
  field_simp [up.ne',show u^2+3*H^2≠0 by positivity,show u^6+3*H^2*u^4≠0 from D.ne'];ring

theorem critical_values {L H u:ℝ}(lp:0<L)(hp:0<H)(up:0<u)(crit:L^2=2*H^2):
    F L (mass L H) u=1+u^2/(2*H^2)-3*H^2/(2*u^2)∧
    FD L (mass L H) u=u/H^2+3*H^2/u^3∧
    FDD L (mass L H) u=1/H^2-9*H^2/u^4:=by
  unfold F FD FDD mass
  rw [crit]
  constructor
  · field_simp [hp.ne',up.ne'];ring
  constructor <;>field_simp [hp.ne',up.ne'] <;>ring

theorem TT_trace(H u:ℝ):trace (T H) (Q H) (A H) u=0:=by
  rw [actual_trace];unfold T;ring

theorem TT_divergence {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(crit:L^2=2*H^2)(i:Ix):
    div (F L (mass L H)) (T H) (Q H) (A H) u i=0:=by
  have up:=hp.trans hu
  have fp:=GLTT.exterior_lapse_pos lp hp hu
  have C:=critical_values lp hp up crit
  rw [actual_div up fp (dF L (mass L H) up) (T_jet H up) (Q_jet H up) (A_jet H up)]
  split_ifs with h
  · rw [C.1,C.2.1]
    unfold T Q Qd A denom denom1
    have dp:0<u^6+3*H^2*u^4:=by positivity
    have ff:0<1+u^2/(2*H^2)-3*H^2/(2*u^2):=C.1 ▸ fp
    have P:H^2*u^2*2-H^4*3+u^4≠0:=by
      rw [show H^2*u^2*2-H^4*3+u^4=(u-H)*(u+H)*(u^2+3*H^2) by ring]
      positivity
    field_simp [up.ne',hp.ne',dp.ne',ff.ne']
    ring_nf
    linear_combination (3*H^2*u^4+9*H^6)*(inv_mul_cancel₀ P)
  · rfl

theorem actual_bolt_eigenvalues {H:ℝ}(hp:0<H):
    T H H=Q H H∧Q H H= -(3/(4*H^2))∧A H H=1/(2*H^2):=by
  unfold T Q A denom
  field_simp [hp.ne'] <;>ring_nf <;>simp

#print axioms T_second
#print axioms TT_trace
#print axioms TT_divergence
#print axioms actual_bolt_eigenvalues
end AdS5CFT4.Gauge.GLTurningTT
