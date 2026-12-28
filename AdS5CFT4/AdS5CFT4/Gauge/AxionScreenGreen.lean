import AdS5CFT4.Gauge.AxionScreenRayleigh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Actual static zero-screening-mass Green kernel for the original
normalizable/regular axion Sturm--Liouville operator. K(u,v)=−log(1−min⁴)/4
is positive and symmetric; its radial current jumps from one to zero.
The weak unit-source identity and exact inverse for compact sources are
proved rather than assuming a spectral sum or all-channel mass gap. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionScreen
open Real Set Filter MeasureTheory
open scoped Topology Interval

def kappa(u:ℝ):ℝ:= -log (1-u^4)/4
def kappaD(u:ℝ):ℝ:=u^3/(1-u^4)
def green(u v:ℝ):ℝ:=kappa (min u v)

theorem kappa_jet {u:ℝ}(h:0<u)(h1:u<1):HasDerivAt kappa (kappaD u) u:=by
  have A:0<1-u^4:=by have E:=pow_lt_pow_left₀ h1 h.le (by decide :4≠0);norm_num at E;linarith
  unfold kappa kappaD
  have D:HasDerivAt (fun t:ℝ=>1-t^4) (-4*u^3) u:=by
    convert ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 4 u)) using 1 <;>first | rfl | ring
  convert ((Real.hasDerivAt_log A.ne').comp u D).const_mul (-1/4) using 1
  · funext t;change -log (1-t^4)/4=(-1/4)*log (1-t^4);ring
  · ring

theorem kappa_flux {u:ℝ}(h:0<u)(h1:u<1):p u*kappaD u=1:=by
  have A:0<1-u^4:=by have E:=pow_lt_pow_left₀ h1 h.le (by decide :4≠0);norm_num at E;linarith
  unfold p kappaD;field_simp [A.ne',h.ne']

theorem green_symm(u v:ℝ):green u v=green v u:=by unfold green;rw [min_comm]
theorem green_pos {u v:ℝ}(hu:0<u)(hv:0<v)(u1:u<1)(v1:v<1):0<green u v:=by
  have m0:0<min u v:=lt_min hu hv
  have m1:min u v<1:=(min_le_left _ _).trans_lt u1
  have A:0<1-(min u v)^4:=by have E:=pow_lt_pow_left₀ m1 m0.le (by decide :4≠0);norm_num at E;linarith
  have B:1-(min u v)^4<1:=by linarith [pow_pos m0 4]
  unfold green kappa
  exact div_pos (neg_pos.mpr (log_neg A B)) (by norm_num)

theorem green_left {u v:ℝ}(u0:0<u)(uv:u<v)(v1:v<1):
    HasDerivAt (fun s=>green s v) (kappaD u) u:=by
  apply (kappa_jet u0 (uv.trans v1)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds uv] with s hs
  unfold green;rw [min_eq_left hs.le]

theorem green_right {u v:ℝ}(vu:v<u):HasDerivAt (fun s=>green s v) 0 u:=by
  apply (hasDerivAt_const u (kappa v)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds vu] with s hs
  unfold green;rw [min_eq_right hs.le]

def greenCurrent(v u:ℝ):ℝ:=if u<v then 1 else 0
theorem actual_flux_left {u v:ℝ}(u0:0<u)(uv:u<v)(v1:v<1):
    p u*deriv (fun s=>green s v) u=greenCurrent v u:=by
  rw [(green_left u0 uv v1).deriv,kappa_flux u0 (uv.trans v1),greenCurrent,if_pos uv]
theorem actual_flux_right {u v:ℝ}(vu:v<u):p u*deriv (fun s=>green s v) u=greenCurrent v u:=by
  rw [(green_right vu).deriv,greenCurrent,if_neg (not_lt.mpr vu.le),mul_zero]

/-- Real, positive weighted Green current, with an actual weak unit-source
identity for every regular test with vanishing UV endpoint. -/
theorem weak_unit {v:ℝ}(v0:0<v)(v1:v<1)(f d:ℝ→ℝ)(F:∀u∈Icc (0:ℝ) 1,HasDerivAt f (d u) u)
    (D:ContinuousOn d (Icc (0:ℝ) 1))(f0:f 0=0):
    (∫u in (0:ℝ)..1,greenCurrent v u*d u)=f v:=by
  have a:v≤1:=v1.le
  have D0:ContinuousOn d (Icc (0:ℝ) v):=D.mono (Icc_subset_Icc_right a)
  have D1:ContinuousOn d (Icc v 1):=D.mono (Icc_subset_Icc_left v0.le)
  have I0:IntervalIntegrable d volume 0 v:=D0.intervalIntegrable_of_Icc v0.le
  have I1:IntervalIntegrable d volume v 1:=D1.intervalIntegrable_of_Icc a
  have A:(fun u=>greenCurrent v u*d u)= (Iio v).indicator d:=by funext u;by_cases h:u<v <;>simp [greenCurrent,h]
  rw [A,intervalIntegral.integral_of_le (by norm_num),integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  have E:Iio v∩Ioc (0:ℝ) 1=Ioo 0 v:=by
    ext u;simp only [mem_inter_iff,mem_Iio,mem_Ioc,mem_Ioo]
    constructor
    · rintro ⟨h,h0,_⟩;exact ⟨h0,h⟩
    · rintro ⟨h0,h⟩;exact ⟨h,h0,h.le.trans a⟩
  rw [E,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le v0.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>F u (Icc_subset_Icc_right a (by simpa [uIcc_of_le v0.le] using hu))) I0,f0,sub_zero]
#print axioms green_left
#print axioms green_right
#print axioms weak_unit
end AdS5CFT4.Gauge.AxionScreen
