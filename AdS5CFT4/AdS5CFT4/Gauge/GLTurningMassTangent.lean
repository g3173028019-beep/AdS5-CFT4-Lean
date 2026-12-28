import AdS5CFT4.Gauge.GLTurningProfiles
/-! Bind the explicit gauge-fixed TT functions to the actual
Schwarzschild mass family and radial diffeomorphism. The mass
jet is unit normalized; the radial lift ξ=H²/(4r³)=L²/(8r³)
is exactly the one that keeps the critical bolt on the same
coordinate locus. Time period is unchanged at the turning point.
This is not an arbitrary solution of a coincidentally related ODE. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real
open AdS5CFT4.Moduli.Global

def shift(H u:ℝ):ℝ:=H^2/(4*u^3)
def shiftD(H u:ℝ):ℝ:= -3*H^2/(4*u^4)
def radiusE(H u e:ℝ):ℝ:=u+e*shift H u
def familyF(L H u e:ℝ):ℝ:=F L (mass L H+e) (radiusE H u e)
def familyR(L H u e:ℝ):ℝ:=(1+e*shiftD H u)^2/familyF L H u e
def familyA(H u e:ℝ):ℝ:=radiusE H u e ^ 2
def fJet(L H u:ℝ):ℝ:=FD L (mass L H) u*shift H u-1/u^2

theorem shift_jet(H:ℝ){u:ℝ}(up:0<u):HasDerivAt (shift H) (shiftD H u) u:=by
  unfold shift shiftD
  apply ((hasDerivAt_const u (H^2)).div (((hasDerivAt_id' u).pow 3).const_mul 4)
    (by change 4*u^3≠0;positivity)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [up.ne'];ring

theorem actual_radius_family_jet(H u:ℝ):HasDerivAt (radiusE H u) (shift H u) 0:=by
  unfold radiusE
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (shift H u)).const_add u

theorem actual_familyF_jet {L H u:ℝ}(lp:0<L)(up:0<u):
    HasDerivAt (familyF L H u) (fJet L H u) 0:=by
  have R:=actual_radius_family_jet H u
  have d:radiusE H u 0=u:=by simp [radiusE]
  have A:=((hasDerivAt_id' (0:ℝ)).const_add (mass L H))
  unfold familyF F fJet FD
  apply (((R.pow 2).div_const (L^2)).const_add 1|>.sub
    (A.div (R.pow 2) (by change (radiusE H u 0)^2≠0;rw [d];positivity))).congr_deriv
  simp only [Pi.pow_apply,d,zero_mul,add_zero,one_mul,zero_add]
  field_simp [up.ne',lp.ne'];ring

theorem actual_familyR_jet {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u):
    HasDerivAt (familyR L H u) (2*shiftD H u/(F L (mass L H) u)-fJet L H u/(F L (mass L H) u)^2) 0:=by
  have up:=hp.trans hu
  have F0:familyF L H u 0=F L (mass L H) u:=by simp [familyF,radiusE]
  have fp:=GLTT.exterior_lapse_pos lp hp hu
  unfold familyR
  apply ((((hasDerivAt_id' (0:ℝ)).mul_const (shiftD H u)).const_add 1).pow 2|>.div
    (actual_familyF_jet lp up) (by rw [F0];exact fp.ne')).congr_deriv
  simp only [Pi.pow_apply,F0,zero_mul,add_zero,one_pow]
  field_simp [fp.ne'];ring

theorem actual_familyA_jet(H u:ℝ):HasDerivAt (familyA H u) (2*u*shift H u) 0:=by
  change HasDerivAt (radiusE H u ^ 2) _ _
  apply ((actual_radius_family_jet H u).pow 2).congr_deriv
  simp [radiusE]

theorem actual_bolt_lift {L H:ℝ}(lp:0<L)(hp:0<H)(crit:L^2=2*H^2):
    shift H H=1/(FD L (mass L H) H*H^2):=by
  have C:=critical_values lp hp hp crit
  rw [C.2.1]
  unfold shift
  field_simp [hp.ne'];ring

theorem actual_TT_mass_tangent {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(crit:L^2=2*H^2):
    T H u=(deriv (familyF L H u) 0)/(F L (mass L H) u)∧
    Q H u=(F L (mass L H) u)*deriv (familyR L H u) 0∧
    A H u=deriv (familyA H u) 0/u^2:=by
  have up:=hp.trans hu
  have C:=critical_values lp hp up crit
  have fact:F L (mass L H) u=(u-H)*(u+H)*(u^2+3*H^2)/(2*H^2*u^2):=by
    rw [C.1];field_simp [hp.ne',up.ne'];ring
  rw [(actual_familyF_jet lp up).deriv,(actual_familyR_jet lp hp hu).deriv,(actual_familyA_jet H u).deriv,
    T_closed H up]
  unfold Q A denom fJet shift shiftD
  rw [fact,C.2.1]
  have dp:0<u^6+3*H^2*u^4:=by positivity
  constructor
  · field_simp [up.ne',hp.ne',sub_ne_zero.mpr hu.ne.symm,show u+H≠0 by positivity,show u^2+3*H^2≠0 by positivity];ring
  constructor
  · field_simp [up.ne',hp.ne',dp.ne',sub_ne_zero.mpr hu.ne.symm,show u+H≠0 by positivity,show u^2+3*H^2≠0 by positivity];ring
  · field_simp [up.ne'];ring

#print axioms shift_jet
#print axioms actual_familyF_jet
#print axioms actual_TT_mass_tangent
#print axioms actual_bolt_lift
end AdS5CFT4.Gauge.GLTurningTT
