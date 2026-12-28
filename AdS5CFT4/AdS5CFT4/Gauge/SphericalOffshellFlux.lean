import AdS5CFT4.Gauge.SphericalOffshellCurvature
import AdS5CFT4.Gauge.SphericalOffshellBolt
import AdS5CFT4.Moduli.D3RoundAction
/-! Actual independent lapse radial jets. The apparently
singular N′ at the bolt occurs only in the physical product
√f N′, with a smooth explicitly measured continuation.
The real action density is −2 d/dr of that regular flux. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalOffshell
open Real Set Filter
open AdS5CFT4.Moduli.Global (F mass FD FDD dF ddF zeroF outside_pos)
open AdS5CFT4.Gauge.SphericalBolt (kappa kappa_pos surface_gravity)
open scoped Topology
def base(h u:ℝ):ℝ:=1+(u^2-h^2)
def fRad(c h u:ℝ):ℝ:=factor c (u^2-h^2)
def fD(c h u:ℝ):ℝ:= -6*u*(c-1)/(base h u)^4
def fDD(c h u:ℝ):ℝ:= -6*(c-1)/(base h u)^4+48*u^2*(c-1)/(base h u)^5
theorem square_diff {h u:ℝ}(hp:0<h)(hu:h≤u):0≤u^2-h^2:=by
  have E:=mul_nonneg (sub_nonneg.mpr hu) (show 0≤u+h by linarith)
  nlinarith
theorem base_pos {h u:ℝ}(hp:0<h)(hu:h≤u):0<base h u:=by unfold base;linarith [square_diff hp hu]
theorem base_jet(h u:ℝ):HasDerivAt (base h) (2*u) u:=by
  unfold base
  simpa using ((((hasDerivAt_id' u).pow 2).sub_const (h^2)).const_add 1)
theorem actual_factor_radial {h u:ℝ}(hp:0<h)(hu:h≤u)(c:ℝ):HasDerivAt (fRad c h) (fD c h u) u:=by
  unfold fRad factor fD
  have P:0<base h u:=base_pos hp hu
  have J:=((hasDerivAt_const u (c-1)).div ((base_jet h u).pow 3) (pow_ne_zero _ P.ne')).const_add 1
  change HasDerivAt (fun t=>1+(c-1)/(base h t)^3) _ u
  apply J.congr_deriv
  simp only [Pi.pow_apply]
  field_simp [P.ne'];ring
theorem actual_factor_second {h u:ℝ}(hp:0<h)(hu:h≤u)(c:ℝ):HasDerivAt (fD c h) (fDD c h u) u:=by
  unfold fD fDD
  have P:=base_pos hp hu
  apply ((((hasDerivAt_id' u).const_mul (-6)).mul_const (c-1)).div ((base_jet h u).pow 4) (pow_ne_zero _ P.ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [P.ne'];ring
theorem actual_lapse_pos {L h K u:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(hu:h<u):0<lapse L h K u:=
  mul_pos (factor_pos (div_pos kp (kappa_pos lp hp)) (square_diff hp hu.le))
    (Real.sqrt_pos.mpr (outside_pos lp hp hu))
def lapseD(L h K u:ℝ):ℝ:=
  fD (c0 L h K) h u*Real.sqrt (F L (mass L h) u)+
  fRad (c0 L h K) h u*FD L (mass L h) u/(2*Real.sqrt (F L (mass L h) u))
theorem actual_lapse_jet {L h K u:ℝ}(lp:0<L)(hp:0<h)(hu:h<u):
    HasDerivAt (lapse L h K) (lapseD L h K u) u:=by
  have P:=outside_pos lp hp hu
  have A:=actual_factor_radial hp hu.le (c0 L h K)
  have B:=((Real.hasDerivAt_sqrt P.ne').comp u (dF L (mass L h) (hp.trans hu)))
  unfold lapse lapseD
  apply (A.fun_mul B).congr_deriv
  simp only [Function.comp_apply];ring
theorem actual_lapseD_diff {L h K u:ℝ}(lp:0<L)(hp:0<h)(hu:h<u):
    DifferentiableAt ℝ (lapseD L h K) u:=by
  have P:=outside_pos lp hp hu
  have S:=((Real.hasDerivAt_sqrt P.ne').comp u (dF L (mass L h) (hp.trans hu))).differentiableAt
  have A: DifferentiableAt ℝ (fD (c0 L h K) h) u:=(actual_factor_second hp hu.le _).differentiableAt
  have W: DifferentiableAt ℝ (fRad (c0 L h K) h) u:=(actual_factor_radial hp hu.le _).differentiableAt
  have B: DifferentiableAt ℝ (FD L (mass L h)) u:=(ddF L (mass L h) (hp.trans hu)).differentiableAt
  exact (A.mul S).add ((W.mul B).div (S.const_mul _) (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr P).ne'))
def regularFlux(L h K u:ℝ):ℝ:=
  u^3*(fD (c0 L h K) h u*F L (mass L h) u+fRad (c0 L h K) h u*FD L (mass L h) u/2)
def fluxD(L h K u:ℝ):ℝ:=
  3*u^2*(fD (c0 L h K) h u*F L (mass L h) u+fRad (c0 L h K) h u*FD L (mass L h) u/2)+
    u^3*(fDD (c0 L h K) h u*F L (mass L h) u+
      3*fD (c0 L h K) h u*FD L (mass L h) u/2+fRad (c0 L h K) h u*FDD L (mass L h) u/2)
theorem actual_regular_flux {L h K u:ℝ}(lp:0<L)(hp:0<h)(hu:h<u):
    lapFlux (F L (mass L h)) (lapseD L h K) u=regularFlux L h K u:=by
  have P:=outside_pos lp hp hu
  have E:=Real.sq_sqrt P.le
  have Z:Real.sqrt (F L (mass L h) u)≠0:=(Real.sqrt_pos.mpr P).ne'
  unfold lapFlux lapseD regularFlux
  calc
    _=u^3*(fD (c0 L h K) h u*(Real.sqrt (F L (mass L h) u))^2+
          fRad (c0 L h K) h u*FD L (mass L h) u/2):=by field_simp [Z]
    _=_:=by rw [E]
theorem regular_flux_jet {L h K u:ℝ}(lp:0<L)(hp:0<h)(hu:h≤u):
    HasDerivAt (regularFlux L h K) (fluxD L h K u) u:=by
  have A:=actual_factor_radial hp hu (c0 L h K)
  have B:=actual_factor_second hp hu (c0 L h K)
  have P:=dF L (mass L h) (hp.trans_le hu)
  have Q:=ddF L (mass L h) (hp.trans_le hu)
  unfold regularFlux fluxD
  apply (((hasDerivAt_id' u).pow 3).fun_mul ((B.fun_mul P).fun_add ((A.fun_mul Q).div_const 2))).congr_deriv
  simp <;>ring <;>simp
theorem actual_flux_bolt {L h K:ℝ}(lp:0<L)(hp:0<h):
    regularFlux L h K h=h^3*K:=by
  unfold regularFlux fRad c0
  rw [zeroF lp hp,sub_self,factor_bolt,show FD L (mass L h) h=2*kappa L h by linarith [(surface_gravity lp hp).1]]
  simp
  field_simp [(kappa_pos lp hp).ne'] <;>simp
theorem actual_bulk_density_regular {L h K u:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(hu:h<u):
    actionDensity L (lapse L h K) (F L (mass L h)) u= -2*fluxD L h K u:=by
  rw [actual_bulk_density lp hp (hp.trans hu) hu (actual_lapse_pos lp hp kp hu) (outside_pos lp hp hu)
    (fun _ ht=>actual_lapse_jet lp hp ht) (actual_lapseD_diff lp hp hu).hasDerivAt]
  have E:(lapFlux (F L (mass L h)) (lapseD L h K))=ᶠ[𝓝 u](regularFlux L h K):=by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact actual_regular_flux lp hp ht
  rw [E.deriv_eq,(regular_flux_jet lp hp hu.le).deriv]
#print axioms actual_lapse_jet
#print axioms actual_regular_flux
#print axioms actual_flux_bolt
#print axioms actual_bulk_density_regular
end AdS5CFT4.Gauge.SphericalOffshell
