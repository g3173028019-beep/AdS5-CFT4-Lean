import AdS5CFT4.Protected.JanusDilatonSolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Nonlinear axion-dilaton Janus, not the spectator approximation.
Original IIB Einstein-frame sigma-model metric dφ²+e^{2φ}da²
is hyperbolic, b=e^(-φ)=Im τ. A semicircle centered on the real
axis gives exact unit-speed geodesic using the original functions,
and the same already verified Janus warp survives its full stress.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real Set Filter
open scoped Topology
def axion(h R s:ℝ):ℝ:=h+R*sinh s/cosh s
def dilaton(R s:ℝ):ℝ:=log (cosh s/R)
def axionSpeed(R s:ℝ):ℝ:=R/(cosh s)^2
def phiSpeed(s:ℝ):ℝ:=sinh s/cosh s
theorem phiSpeed_jet(s:ℝ):
    HasDerivAt phiSpeed (1/(cosh s)^2) s:=by
  unfold phiSpeed
  apply ((hasDerivAt_sinh s).div (hasDerivAt_cosh s) (cosh_pos s).ne').congr_deriv
  field_simp [(cosh_pos s).ne']
  linarith [cosh_sq_sub_sinh_sq s]
theorem axion_jet(h R s:ℝ):HasDerivAt (axion h R) (axionSpeed R s) s:=by
  have j:=((phiSpeed_jet s).const_mul R).const_add h
  unfold axionSpeed
  convert j using 1
  · funext t;unfold axion phiSpeed;ring
  · ring
theorem dilaton_jet {R:ℝ}(hR:0<R)(s:ℝ):HasDerivAt (dilaton R) (phiSpeed s) s:=by
  unfold dilaton phiSpeed
  apply (((hasDerivAt_cosh s).div_const R).log (div_pos (cosh_pos s) hR).ne').congr_deriv
  field_simp [(cosh_pos s).ne',hR.ne'] <;>ring
theorem axionSpeed_jet(R s:ℝ):
    HasDerivAt (axionSpeed R) (-2*phiSpeed s*axionSpeed R s) s:=by
  unfold axionSpeed phiSpeed
  apply ((hasDerivAt_const s R).div ((hasDerivAt_cosh s).pow 2) (pow_ne_zero 2 (cosh_pos s).ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [(cosh_pos s).ne'];ring
theorem exact_coupling {R:ℝ}(hR:0<R)(s:ℝ):
    exp (2*dilaton R s)=(cosh s/R)^2:=by
  unfold dilaton
  rw [show exp (2*log (cosh s/R))=(exp (log (cosh s/R)))^2 by rw [←exp_nat_mul];norm_num,
    exp_log (div_pos (cosh_pos s) hR)]
theorem exact_imag {R:ℝ}(hR:0<R)(s:ℝ):
    exp (-dilaton R s)=R/cosh s:=by
  unfold dilaton
  rw [exp_neg,exp_log (div_pos (cosh_pos s) hR),inv_div]
theorem original_phi_geodesic {R:ℝ}(hR:0<R)(s:ℝ):
    1/(cosh s)^2=exp (2*dilaton R s)*(axionSpeed R s)^2:=by
  rw [exact_coupling hR];unfold axionSpeed
  field_simp [hR.ne',(cosh_pos s).ne']
  <;>ring
theorem unit_target_stress {R:ℝ}(hR:0<R)(s:ℝ):
    (phiSpeed s)^2+exp (2*dilaton R s)*(axionSpeed R s)^2=1:=by
  rw [←original_phi_geodesic hR]
  unfold phiSpeed
  field_simp [(cosh_pos s).ne']
  linarith [cosh_sq_sub_sinh_sq s]

def rapidity(B:Branch)(s0 u:ℝ):ℝ:=B.phi u+s0
def fullAxion(B:Branch)(h R s0 u:ℝ):ℝ:=axion h R (rapidity B s0 u)
def fullPhi(B:Branch)(R s0 u:ℝ):ℝ:=dilaton R (rapidity B s0 u)
def fullAxionP(B:Branch)(R s0 u:ℝ):ℝ:=axionSpeed R (rapidity B s0 u)*B.pp u
def fullPhiP(B:Branch)(s0 u:ℝ):ℝ:=phiSpeed (rapidity B s0 u)*B.pp u
theorem rapidity_jet(B:Branch)(s0 u:ℝ):HasDerivAt (rapidity B s0) (B.pp u) u:=
  (B.phi_jet u).add_const s0
theorem full_axion_jet(B:Branch)(h R s0 u:ℝ):
    HasDerivAt (fullAxion B h R s0) (fullAxionP B R s0 u) u:=
  (axion_jet h R (rapidity B s0 u)).comp u (rapidity_jet B s0 u)
theorem full_phi_jet(B:Branch){R:ℝ}(hR:0<R)(s0 u:ℝ):
    HasDerivAt (fullPhi B R s0) (fullPhiP B s0 u) u:=
  (dilaton_jet hR (rapidity B s0 u)).comp u (rapidity_jet B s0 u)
theorem full_axion_second(B:Branch)(R s0 u:ℝ):
    HasDerivAt (fullAxionP B R s0)
      (-4*B.Ap u*fullAxionP B R s0 u-2*fullPhiP B s0 u*fullAxionP B R s0 u) u:=by
  unfold fullAxionP fullPhiP
  apply (((axionSpeed_jet R (rapidity B s0 u)).comp u (rapidity_jet B s0 u)).mul (B.phi_second u)).congr_deriv
  simp only [Function.comp_apply];ring
theorem full_phi_second(B:Branch){R:ℝ}(hR:0<R)(s0 u:ℝ):
    HasDerivAt (fullPhiP B s0)
      (-4*B.Ap u*fullPhiP B s0 u+exp (2*fullPhi B R s0 u)*(fullAxionP B R s0 u)^2) u:=by
  unfold fullPhiP fullAxionP fullPhi
  apply (((phiSpeed_jet (rapidity B s0 u)).comp u (rapidity_jet B s0 u)).mul (B.phi_second u)).congr_deriv
  rw [original_phi_geodesic hR]
  simp only [Function.comp_apply];ring
theorem full_target_stress(B:Branch){R:ℝ}(hR:0<R)(s0 u:ℝ):
    (fullPhiP B s0 u)^2+exp (2*fullPhi B R s0 u)*(fullAxionP B R s0 u)^2=(B.pp u)^2:=by
  unfold fullPhiP fullPhi fullAxionP
  have E:=unit_target_stress hR (rapidity B s0 u)
  linear_combination (B.pp u)^2*E
#print axioms axion_jet
#print axioms full_phi_second
#print axioms full_target_stress
end AdS5CFT4.Gauge.JanusTau
