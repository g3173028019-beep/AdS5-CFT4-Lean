import AdS5CFT4.Gauge.RNOffshellMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! True off-shell charged bulk+GH+fixed-flux action on the smooth
disk. The Maxwell boundary Legendre term cancels the whole extra
electric-density primitive; the bolt term remains geometric.
No conical defect entropy is inserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real Filter Set MeasureTheory
open scoped Topology Interval
def pref(G β:ℝ):ℝ:=β*(2*Real.pi^2)/(16*Real.pi*G)
def rawAction(L G β h a K c:ℝ):ℝ:=
  -pref G β*(∫u in h..c,actionDensity L h a K u)-
  2*pref G β*(sqrt (edgeGram L h a K c).det*traceK L h a K c)+
  pref G β*boundaryLegendreDensity L h a K c
theorem jetf_cont{L h a r:ℝ}(rp:0<r):ContinuousAt (fdd L h a) r:=by
  have B:ContinuousAt (fun t:ℝ=>t^4) r:=by fun_prop
  have E:ContinuousAt (fun t:ℝ=>6*AdS5CFT4.Moduli.Global.RN.mass L h a/t^4) r:=
    continuousAt_const.div B (show (fun t:ℝ=>t^4) r≠0 by positivity)
  have Bs:ContinuousAt (fun t:ℝ=>3*t^6) r:=by fun_prop
  have Q:ContinuousAt (fun t:ℝ=>20*a^2/(3*t^6)) r:=
    continuousAt_const.div Bs (show (fun t:ℝ=>3*t^6) r≠0 by positivity)
  unfold fdd AdS5CFT4.Moduli.Charge.jetFF
  exact (continuousAt_const.sub E).add Q
theorem ndd_cont{L h a K r:ℝ}(rp:0<r):ContinuousAt (ndd L h a K) r:=by
  have B:ContinuousAt (fun t:ℝ=>t^6) r:=by fun_prop
  unfold ndd
  exact continuousAt_const.div B (show (fun t:ℝ=>t^6) r≠0 by positivity)
theorem fluxD_cont{L h a K r:ℝ}(rp:0<r):ContinuousAt (fluxD L h a K) r:=by
  have N0:=(n_jet L h a K rp).continuousAt
  have N1:=(nd_jet L h a K rp).continuousAt
  have N2:=ndd_cont (L:=L) (h:=h) (a:=a) (K:=K) rp
  have F0:=(actual_f_jet L h a rp).continuousAt
  have F1:=(actual_fd_jet L h a rp).continuousAt
  have F2:=jetf_cont (L:=L) (h:=h) (a:=a) rp
  unfold fluxD
  exact ((((continuousAt_id.pow 2).const_mul 3).mul ((N1.mul F0).add ((N0.mul F1).div_const 2))).add
    ((continuousAt_id.pow 3).mul (((N2.mul F0).add (((N1.const_mul 3).mul F1).div_const 2)).add
      ((N0.mul F2).div_const 2))))
theorem pd_cont{L h a K r:ℝ}(rp:0<r):ContinuousAt (pd L h a K) r:=by
  unfold pd
  exact (((n_jet L h a K rp).continuousAt.const_mul (2*a)).div
    (continuousAt_id.pow 3) (pow_ne_zero _ rp.ne'))
theorem actual_density_integral{L h a K c:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hc:h<c):
    (∫u in h..c,actionDensity L h a K u)=
      -2*(regularFlux L h a K c-regularFlux L h a K h)+2*a*p L h a K c:=by
  have FC:ContinuousOn (fluxD L h a K) (uIcc h c):=by
    rw [uIcc_of_le hc.le]
    intro u hu
    exact (fluxD_cont (hp.trans_le hu.1)).continuousWithinAt
  have PC:ContinuousOn (pd L h a K) (uIcc h c):=by
    rw [uIcc_of_le hc.le]
    intro u hu
    exact (pd_cont (hp.trans_le hu.1)).continuousWithinAt
  calc
    (∫ u in h..c,actionDensity L h a K u) = (∫ u in h..c,(-2:ℝ)*fluxD L h a K u+2*a*pd L h a K u) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hc.le
      intro u hu;exact actual_actionDensity lp hp kp T hu.1
    _ = _ := by
      rw [intervalIntegral.integral_add (FC.intervalIntegrable.const_mul _) (PC.intervalIntegrable.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>regFlux_jet
          (by rw [uIcc_of_le hc.le] at hu;exact hp.trans_le hu.1)) FC.intervalIntegrable,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>p_jet L h a K
          (by rw [uIcc_of_le hc.le] at hu;exact hp.trans_le hu.1)) PC.intervalIntegrable,
        p_bolt,sub_zero]
theorem actual_raw_canonical{L h a K c:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hc:h<c)(G β:ℝ):
    rawAction L G β h a K c= -2*pref G β*(h^3*K+3*n L h a K c*c^2*f L h a c):=by
  unfold rawAction
  rw [actual_density_integral lp hp kp T hc,actual_gh lp hp kp T hc,
    actual_boundary_legendre lp hp kp T hc,bolt_flux lp hp T]
  ring
#print axioms actual_density_integral
#print axioms actual_raw_canonical
end AdS5CFT4.Gauge.RNOffshell
