import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/-! # Three-dimensional normalized transverse point shock
This is the genuine 3D Yukawa kernel. Contraction with a general radial
test gives a unit point source, including the singular origin. A 2D
Bessel kernel or a bare exponential would not have this normalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos
open Real Filter Set MeasureTheory
open scoped Topology Interval
def yukawa (m r:ℝ):=exp (-m*r)/(4*π*r)
def yD (m r:ℝ):= -exp (-m*r)*(1+m*r)/(4*π*r^2)
def yDD (m r:ℝ):=exp (-m*r)*(m^2*r^2+2*m*r+2)/(4*π*r^3)
theorem y_jet (m:ℝ) {r:ℝ} (hr:0<r):HasDerivAt (yukawa m) (yD m r) r ∧ HasDerivAt (yD m) (yDD m r) r:=by
  have y:=hasDerivAt_id' r
  have e:=(y.const_mul (-m)).exp
  constructor
  · apply (e.div (y.const_mul (4*π)) (by positivity)).congr_deriv
    dsimp [yD];field_simp [pi_ne_zero,hr.ne'] <;>ring
  · have D:=(e.neg.mul ((y.const_mul m).const_add 1)).div ((y.pow 2).const_mul (4*π)) (by simpa [Pi.pow_apply] using mul_ne_zero (show 4*π≠0 by positivity) (pow_ne_zero 2 hr.ne'))
    apply D.congr_deriv;simp [yDD,Pi.pow_apply];field_simp [pi_ne_zero,hr.ne'] <;>ring
theorem screened_eq (m:ℝ) {r:ℝ} (hr:0<r):
    -yDD m r-2/r*yD m r+m^2*yukawa m r=0:=by unfold yDD yD yukawa;field_simp [hr.ne',pi_ne_zero] <;>ring
theorem unit_flux (m:ℝ):Tendsto (fun r=> -(4*π*r^2)*deriv (yukawa m) r) (𝓝[>] 0) (𝓝 1):=by
  have q:ContinuousAt (fun r:ℝ=>exp (-m*r)*(1+m*r)) 0:=by fun_prop
  have l:=q.continuousWithinAt (s:=Ioi 0)
  have L:Tendsto (fun r:ℝ=>exp (-m*r)*(1+m*r)) (𝓝[>] 0) (𝓝 1):=by simpa using l.tendsto
  apply L.congr';filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(y_jet m hr).1.deriv];unfold yD;field_simp [hr.out.ne',pi_ne_zero] <;>ring
def wr (m:ℝ) (a d:ℝ→ℝ) (r:ℝ):= -exp (-m*r)*((1+m*r)*a r+r*d r)
def weighed (m:ℝ) (a d e:ℝ→ℝ) (r:ℝ):=exp (-m*r)*(-r*e r-2*d r+r*m^2*a r)
theorem wr_action (m:ℝ) (a d e:ℝ→ℝ) {r:ℝ} (da:HasDerivAt a (d r) r) (dd:HasDerivAt d (e r) r):HasDerivAt (wr m a d) (weighed m a d e r) r:=by
  have x:=hasDerivAt_id' r
  have D:=((x.const_mul (-m)).exp.neg).mul ((((x.const_mul m).const_add 1).mul da).add (x.mul dd))
  apply D.congr_deriv;simp [weighed];ring
theorem test_density (m:ℝ) (a d e:ℝ→ℝ) {r:ℝ} (hr:0<r):
    4*π*r^2*yukawa m r*(-e r-2/r*d r+m^2*a r)=weighed m a d e r:=by
  unfold yukawa weighed;field_simp [hr.ne',pi_ne_zero] <;>ring
theorem point_source (m:ℝ) {R:ℝ} (hR:0<R) (a d e:ℝ→ℝ)
    (da:∀r∈Icc 0 R,HasDerivAt a (d r) r) (dd:∀r∈Icc 0 R,HasDerivAt d (e r) r)
    (ec:ContinuousOn e (Icc 0 R)) (az:a R=0) (dz:d R=0):
    (∫r in (0:ℝ)..R,4*π*r^2*yukawa m r*(-e r-2/r*d r+m^2*a r))=a 0:=by
  have H (r) (hr:r∈Icc 0 R):=wr_action m a d e (da r hr) (dd r hr)
  have ac:ContinuousOn a (Icc 0 R):=fun r hr=>(da r hr).continuousAt.continuousWithinAt
  have dc:ContinuousOn d (Icc 0 R):=fun r hr=>(dd r hr).continuousAt.continuousWithinAt
  have ic:ContinuousOn (weighed m a d e) (Icc 0 R):=by unfold weighed;fun_prop
  have P:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=wr m a d) (f':=weighed m a d e)
    (fun r hr=>H r (by simpa [uIcc_of_le hR.le] using hr)) (ic.intervalIntegrable_of_Icc hR.le)
  rw [intervalIntegral.integral_congr_Ioo_of_le hR.le (fun r hr=>test_density m a d e hr.1),P]
  simp [wr,az,dz]
#print axioms unit_flux
#print axioms point_source
end AdS5CFT4.Gauge.Chaos
