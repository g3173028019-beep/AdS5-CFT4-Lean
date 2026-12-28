import AdS5CFT4.Gauge.KerrHydroMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Exact actual FG radial map compared to pure AdS in the same
boundary frame. The difference from the pure AdS logarithmic
primitive has a regular cubic integrand, so the state-dependent
quartic coefficient does not require a formal inversion series. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHydro
open Real Filter Set MeasureTheory
open scoped Topology Interval
def root(m b y:ℝ):ℝ:=sqrt (lapseY m b y)
def root0(y:ℝ):ℝ:=sqrt (1+y^2)
def coeff(m b y:ℝ):ℝ:=(a m b-c m b*y^2)/(root m b y*root0 y*(root m b y+root0 y))
def correction(m b y:ℝ):ℝ:=y^3*coeff m b y
def J(m b y:ℝ):ℝ:=∫t in (0:ℝ)..y,correction m b t
def z0(y:ℝ):ℝ:=2*y/(1+root0 y)
def scale(m b y:ℝ):ℝ:=exp (J m b y)
def fg(m b y:ℝ):ℝ:=z0 y*scale m b y
theorem root_cont(m b:ℝ):Continuous (root m b):=by unfold root lapseY;fun_prop
theorem root0_cont:Continuous root0:=by unfold root0;fun_prop
theorem coeff_zero(m b:ℝ):coeff m b 0=a m b/2:=by norm_num [coeff,root,root0,lapseY]
theorem coeff_cont {m b y:ℝ}(hp:0<lapseY m b y):ContinuousAt (coeff m b) y:=by
  have R:0<root m b y:=sqrt_pos.2 hp
  have R0:0<root0 y:=by unfold root0;positivity
  have D:Continuous (fun y=>root m b y*root0 y*(root m b y+root0 y)):=
    ((root_cont m b).mul root0_cont).mul ((root_cont m b).add root0_cont)
  exact (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).continuousAt.div D.continuousAt
    (mul_ne_zero (mul_ne_zero R.ne' R0.ne') (add_pos R R0).ne')
theorem correction_cont {m b y:ℝ}(hp:0<lapseY m b y):ContinuousAt (correction m b) y:=
  (continuous_id.pow 3).continuousAt.mul (coeff_cont hp)
theorem correction_measurable(m b:ℝ):Measurable (correction m b):=by
  have A:Continuous (fun t:ℝ=>t^3):=by fun_prop
  have B:Continuous (fun t:ℝ=>a m b-c m b*t^2):=by fun_prop
  have D:Continuous (fun y=>root m b y*root0 y*(root m b y+root0 y)):=
    ((root_cont m b).mul root0_cont).mul ((root_cont m b).add root0_cont)
  unfold correction coeff
  exact A.measurable.mul (B.measurable.div D.measurable)
theorem J_jet {m b y:ℝ}(hy:0≤y)(P:∀t∈Icc (0:ℝ) y,0<lapseY m b t):
    HasDerivAt (J m b) (correction m b y) y:=by
  have I:IntervalIntegrable (correction m b) volume 0 y:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    intro t ht
    exact (correction_cont (P t ht)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right I
    (correction_measurable m b).stronglyMeasurable.stronglyMeasurableAtFilter
    (correction_cont (P y ⟨hy,le_rfl⟩))
theorem correction_exact {m b y:ℝ}(hy:0<y)(hp:0<lapseY m b y):
    correction m b y=(1/root m b y-1/root0 y)/y:=by
  have R:0<root m b y:=sqrt_pos.2 hp
  have R0:0<root0 y:=by unfold root0;positivity
  have A:(root m b y)^2=lapseY m b y:=sq_sqrt hp.le
  have B:(root0 y)^2=1+y^2:=sq_sqrt (by positivity)
  unfold correction coeff
  field_simp [hy.ne',R.ne',R0.ne',(add_pos R R0).ne']
  unfold lapseY at A
  linear_combination A-B
theorem z0_jet {y:ℝ}:HasDerivAt z0 (2/(root0 y*(1+root0 y))) y:=by
  have R:0<root0 y:=by unfold root0;positivity
  have D:HasDerivAt root0 (y/root0 y) y:=by
    have V:=((hasDerivAt_pow 2 y).const_add 1).sqrt (by positivity: (1:ℝ)+y^2≠0)
    unfold root0
    convert V using 1 <;> norm_num <;> ring
  have E:HasDerivAt (fun y:ℝ=>1+root0 y) (y/root0 y) y:=D.const_add 1
  apply (((hasDerivAt_id' y).const_mul 2).div E (by positivity)).congr_deriv
  have S:(root0 y)^2=1+y^2:=sq_sqrt (by positivity)
  field_simp [R.ne',show 1+root0 y≠0 by positivity]
  linear_combination S
theorem vacuum_identity(y:ℝ): (2/(1+root0 y))^2=(1-z0 y^2/4)^2:=by
  have R:0<root0 y:=by unfold root0;positivity
  have S:(root0 y)^2=1+y^2:=sq_sqrt (by positivity)
  have E:2/(1+root0 y)=1-z0 y^2/4:=by
    unfold z0
    field_simp [show 1+root0 y≠0 by positivity]
    linear_combination -4*S
  rw [E]
theorem actual_FG_jet {m b y:ℝ}(hy:0<y)(P:∀t∈Icc (0:ℝ) y,0<lapseY m b t):
    HasDerivAt (fg m b) (fg m b y/(y*root m b y)) y:=by
  have R:0<root m b y:=sqrt_pos.2 (P y ⟨hy.le,le_rfl⟩)
  have R0:0<root0 y:=by unfold root0;positivity
  have D:=z0_jet (y:=y)
  have E:HasDerivAt (scale m b) (exp (J m b y)*correction m b y) y:=(J_jet hy.le P).exp
  apply (D.mul E).congr_deriv
  rw [correction_exact hy (P y ⟨hy.le,le_rfl⟩)]
  unfold fg z0 scale
  field_simp [R.ne',R0.ne',hy.ne',show 1+root0 y≠0 by positivity]
  <;>ring
theorem fg_positive {m b y:ℝ}(hy:0<y):0<fg m b y:=by
  have R:0<root0 y:=by unfold root0;positivity
  unfold fg scale z0
  positivity
theorem actual_radial_match {m b y:ℝ}(hy:0<y)(P:∀t∈Icc (0:ℝ) y,0<lapseY m b t):
    (deriv (fg m b) y)^2/(fg m b y)^2=1/(y^2*lapseY m b y):=by
  rw [(actual_FG_jet hy P).deriv,div_pow,mul_pow]
  have R:(root m b y)^2=lapseY m b y:=sq_sqrt (P y ⟨hy.le,le_rfl⟩).le
  rw [R]
  field_simp [(fg_positive hy).ne',hy.ne',(P y ⟨hy.le,le_rfl⟩).ne']
#print axioms correction_exact
#print axioms actual_FG_jet
#print axioms actual_radial_match
end AdS5CFT4.Gauge.KerrHydro
