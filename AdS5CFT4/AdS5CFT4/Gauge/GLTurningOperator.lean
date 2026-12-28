import AdS5CFT4.Gauge.GLTurningProfiles
import AdS5CFT4.Gauge.GLTurningRough
import AdS5CFT4.Gauge.GLTurningCurvature
/-! Explicit zero mode of the genuine Einstein-shifted TT
operator on the critical Euclidean Schwarzschild-AdS5 saddle.
Both original nonholonomic derivative/curvature operators are
independently checked. This is a static massless l=0 mode;
its physical source and bolt checks are separate and it does
not imply a growing Lorentzian mode. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Global
def shifted(f T Q A:ℝ→ℝ)(u:ℝ)(i j:Ix):ℝ:= -rough f T Q A u i j-2*curvature f T Q A u i j

theorem actual_zero_mode {L H u:ℝ}(lp:0<L)(hp:0<H)(hu:H<u)(crit:L^2=2*H^2)(i j:Ix):
    shifted (F L (mass L H)) (T H) (Q H) (A H) u i j=0:=by
  have up:=hp.trans hu
  have fp:=GLTT.exterior_lapse_pos lp hp hu
  have C:=critical_values lp hp up crit
  unfold shifted
  rw [actual_rough_all up fp (fun z zp=>dF L (mass L H) zp)
      (fun z zp=>T_jet H zp) (fun z zp=>Q_jet H zp) (fun z zp=>A_jet H zp)
      (T_second H up) (Q_second H up) (A_second H up),
    actual_curvature_all up fp (fun z zp=>dF L (mass L H) zp) (ddF L (mass L H) up)]
  have fact:F L (mass L H) u=(u-H)*(u+H)*(u^2+3*H^2)/(2*H^2*u^2):=by
    rw [C.1];field_simp [hp.ne',up.ne'];ring
  rw [fact,C.2.1,C.2.2]
  split_ifs with E
  · subst j
    have dp:0<u^6+3*H^2*u^4:=by positivity
    have ff:0<1+u^2/(2*H^2)-3*H^2/(2*u^2):=C.1 ▸ fp
    cases i <;>norm_num [roughExpected,curvExpected,scalarRad,T,Td,Tdd,Q,Qd,Qdd,A,Ad,Add,denom,denom1,denom2] <;>
      field_simp [up.ne',hp.ne',dp.ne',sub_ne_zero.mpr hu.ne.symm,show u+H≠0 by positivity,show u^2+3*H^2≠0 by positivity] <;>ring
  · ring

#print axioms actual_zero_mode
end AdS5CFT4.Gauge.GLTurningTT
