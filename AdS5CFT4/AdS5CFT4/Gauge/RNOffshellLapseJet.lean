import AdS5CFT4.Gauge.RNOffshellElectric
import AdS5CFT4.Gauge.SphericalOffshellCurvature
/-! Genuine charged lapse radial derivative and constrained
Einstein–Maxwell bulk action. The arbitrary N,f curvature
contraction from the previously verified neutral work is reused
unchanged; the charged spatial constraint is derived afresh. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real Complex Set
open AdS5CFT4.Moduli.Global.RN
open AdS5CFT4.Gauge.SphericalOffshell (scalar spatialScalar actual_scalar lapFlux actual_lap_flux_jet)
open scoped Topology
def nd(L h a K r:ℝ):ℝ:= -4*(c0 L h a K-1)*h^4/r^5
def ndd(L h a K r:ℝ):ℝ:=20*(c0 L h a K-1)*h^4/r^6
def ND(L h a K r:ℝ):ℝ:=nd L h a K r*sqrt (f L h a r)+
  n L h a K r*fd L h a r/(2*sqrt (f L h a r))
def NDD(L h a K r:ℝ):ℝ:=ndd L h a K r*sqrt (f L h a r)+
  nd L h a K r*fd L h a r/sqrt (f L h a r)+
  n L h a K r*fdd L h a r/(2*sqrt (f L h a r))-
  n L h a K r*(fd L h a r)^2/(4*(sqrt (f L h a r))^3)
theorem n_jet(L h a K:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (n L h a K) (nd L h a K r) r:=by
  have J:HasDerivAt (fun s=>1+(c0 L h a K-1)*h^4/s^4) (nd L h a K r) r:=by
    apply (((hasDerivAt_const r ((c0 L h a K-1)*h^4)).div
      ((hasDerivAt_id' r).pow 4) (pow_ne_zero _ rp.ne')).const_add 1).congr_deriv
    unfold nd
    simp
    field_simp [rp.ne'] <;>ring
  have E:n L h a K=(fun s=>1+(c0 L h a K-1)*h^4/s^4):=by
    funext s;unfold n n0;ring
  rwa [E]
theorem nd_jet(L h a K:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (nd L h a K) (ndd L h a K r) r:=by
  unfold nd ndd
  apply ((hasDerivAt_const r (-4*(c0 L h a K-1)*h^4)).div
    ((hasDerivAt_id' r).pow 5) (pow_ne_zero _ rp.ne')).congr_deriv
  simp
  field_simp [rp.ne'] <;>ring
theorem N_jet {L h a K r:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(hr:h<r):
    HasDerivAt (N L h a K) (ND L h a K r) r:=by
  have R:=hp.trans hr
  have F:=f_ext_pos lp hp T hr
  have S:HasDerivAt (fun s=>sqrt (f L h a s)) (fd L h a r/(2*sqrt (f L h a r))) r:=by
    apply ((Real.hasDerivAt_sqrt F.ne').comp r (actual_f_jet L h a R)).congr_deriv
    ring
  apply ((n_jet L h a K R).fun_mul S).congr_deriv
  unfold ND;ring
theorem ND_jet {L h a K r:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(hr:h<r):
    HasDerivAt (ND L h a K) (NDD L h a K r) r:=by
  have R:=hp.trans hr
  have F:=f_ext_pos lp hp T hr
  have S:HasDerivAt (fun s=>sqrt (f L h a s)) (fd L h a r/(2*sqrt (f L h a r))) r:=by
    apply ((Real.hasDerivAt_sqrt F.ne').comp r (actual_f_jet L h a R)).congr_deriv
    ring
  have S0:=sqrt_pos.mpr F
  unfold ND
  apply (((nd_jet L h a K R).fun_mul S).add
    (((n_jet L h a K R).fun_mul (actual_fd_jet L h a R)).div
      (S.const_mul 2) (by positivity))).congr_deriv
  unfold NDD
  field_simp [S0.ne'];ring
def regularFlux(L h a K r:ℝ):ℝ:=r^3*(nd L h a K r*f L h a r+n L h a K r*fd L h a r/2)
def fluxD(L h a K r:ℝ):ℝ:=
  3*r^2*(nd L h a K r*f L h a r+n L h a K r*fd L h a r/2)+
  r^3*(ndd L h a K r*f L h a r+3*nd L h a K r*fd L h a r/2+n L h a K r*fdd L h a r/2)
theorem regFlux_jet {L h a K r:ℝ}(rp:0<r):
    HasDerivAt (regularFlux L h a K) (fluxD L h a K r) r:=by
  unfold regularFlux
  apply (((hasDerivAt_id' r).pow 3).fun_mul (((nd_jet L h a K rp).fun_mul (actual_f_jet L h a rp)).add
    (((n_jet L h a K rp).fun_mul (actual_fd_jet L h a rp)).div_const 2))).congr_deriv
  unfold fluxD; simp only [Pi.add_apply,Pi.pow_apply,id_eq];ring
theorem actual_lap_regular{L h a K r:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(hr:h<r):
    lapFlux (f L h a) (ND L h a K) r=regularFlux L h a K r:=by
  have F:=f_ext_pos lp hp T hr
  unfold lapFlux ND regularFlux
  have S:=sqrt_pos.mpr F
  field_simp [S.ne']
  rw [sq_sqrt F.le]
  ring
theorem bolt_flux{L h a K:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a):
    regularFlux L h a K h=h^3*K:=by
  unfold regularFlux n
  rw [(horizon_exact lp hp a).1,(horizon_exact lp hp a).2,sub_self,n0_zero hp]
  unfold c0
  field_simp [(κ_pos hp T).ne'];ring
theorem spatial_constraint{L h a r:ℝ}(lp:0<L)(rp:0<r):
    spatialScalar r (f L h a r) (fd L h a r)= -12/L^2+2*a^2/r^6:=by
  unfold spatialScalar f fd lapse AdS5CFT4.Moduli.Charge.blackF AdS5CFT4.Moduli.Charge.jetF
  field_simp [lp.ne',rp.ne'];ring
def rawDensity(L h a K r:ℝ):ℝ:=
  volume L h a K r*(scalar (N L h a K) (f L h a) r+12/L^2+
    2*a^2/r^6)
theorem actual_bulk_density{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    rawDensity L h a K r= -2*fluxD L h a K r+2*a*pd L h a K r:=by
  have R:=hp.trans hr
  have F:=f_ext_pos lp hp T hr
  have P:=N_positive lp hp kp T hr
  have B:=n_positive hp kp T hr.le
  have H:=actual_scalar R hr P F (fun t ht=>N_jet lp hp T ht)
    (fun t ht=>actual_f_jet L h a (hp.trans ht)) (ND_jet lp hp T hr) (actual_fd_jet L h a R)
  have J:lapFlux (f L h a) (ND L h a K)=ᶠ[𝓝 r] regularFlux L h a K:=
    (eventually_gt_nhds hr).mono (fun s hs=>actual_lap_regular lp hp T hs)
  have D:=J.deriv_eq
  rw [(regFlux_jet (L:=L) (h:=h) (a:=a) (K:=K) R).deriv,
    (actual_lap_flux_jet F (actual_f_jet L h a R) (ND_jet lp hp T hr)).deriv] at D
  unfold rawDensity
  rw [H,spatial_constraint lp R,←D,N,volume,pd]
  have S:=sqrt_pos.mpr F
  field_simp [B.ne',S.ne',R.ne']
  -- after clearing the charged lapse factor, only sqrt(f)^2=f remains
  rw [sq_sqrt F.le]
  ring
#print axioms regFlux_jet
#print axioms spatial_constraint
#print axioms actual_bulk_density
end AdS5CFT4.Gauge.RNOffshell
