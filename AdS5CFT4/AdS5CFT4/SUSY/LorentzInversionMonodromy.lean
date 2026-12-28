import AdS5CFT4.SUSY.LocalCircleLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual crossed-power winding around the branch point 1,
using the already verified explicit circle and overlapping
local analytic logarithm charts. The other logarithm of z
is holomorphic all around this circle in the right half-plane.
The two orientations and endpoint phases are not postulated. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open Real Filter
open scoped Topology
open LocalCircleLog

def crossedPower(d r t:ℝ):ℂ:=Complex.exp ((d:ℂ)*(Complex.log (path r t)-lift r t))
def powerChart(d r t:ℝ)(z:ℂ):ℂ:=
 Complex.exp ((d:ℂ)*(Complex.log z-localLog r t z))
def basePower(d r:ℝ):ℂ:=Complex.exp ((d:ℂ)*(Complex.log (1-(r:ℂ))-(Real.log r:ℂ)))
def dDisc(d r:ℝ):ℂ:=
 crossedPower d r 0-(crossedPower d r (2*π)+crossedPower d r (-2*π))/2

lemma path_right{r:ℝ}(p:0<r)(q:r<1)(t:ℝ):(path r t).re>0:=by
 have H:‖(r:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖=r:=by
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
 have E:=Complex.re_le_norm ((r:ℂ)*Complex.exp ((t:ℂ)*Complex.I))
 rw [H] at E
 unfold path
 simp only [Complex.sub_re,Complex.one_re]
 linarith

theorem power_chart_analytic{r:ℝ}(p:0<r)(q:r<1)(d t:ℝ):
 AnalyticAt ℂ (powerChart d r t) (path r t):=by
 have h: path r t ∈ Complex.slitPlane:=Or.inl (path_right p q t)
 unfold powerChart
 exact (analyticAt_const.mul ((analyticAt_id.clog h).sub (chart_an p q t))).cexp'

theorem power_chart_matches{r:ℝ}(p:0<r)(d t u:ℝ)(h:|u-t|<π):
 powerChart d r t (path r u)=crossedPower d r u:=by
 unfold powerChart crossedPower
 rw [chart_path p t u h]

/-- Actual initial neighborhood log sheet. This is the
generic local part of the earlier stress-block chart argument;
the real-power block is a new analytic function on it. -/
lemma initial_log{r:ℝ}(p:0<r)(q:r<1):
 (localLog r 0)=ᶠ[𝓝 (path r 0)](fun z=>Complex.log (1-z)):=by
 have I:(localLog r 0 (path r 0)).im=0:=by
  rw [chart_path p 0 0 (by simpa using pi_pos),(turns r).2.2.1]
  exact Complex.ofReal_im _
 have C:ContinuousAt (fun z↦(localLog r 0 z).im) (path r 0):=
  Complex.continuous_im.continuousAt.comp (chart_an p q 0).continuousAt
 have U:(localLog r 0 (path r 0)).im<π:=by rw [I];exact pi_pos
 have D:-π<(localLog r 0 (path r 0)).im:=by rw [I];simpa using pi_pos
 have N:path r 0≠1:=(avoids p q 0).2
 filter_upwards [C.eventually_lt continuousAt_const U,
    continuousAt_const.eventually_lt C D,eventually_ne_nhds N] with z hz hz' hne
 have E:Complex.exp (localLog r 0 z)=1-z:=by
  unfold localLog
  rw [Complex.exp_add,lifted p,(turns r).1,sub_sub_cancel,Complex.exp_log]
  · field_simp [Complex.ofReal_ne_zero.mpr p.ne']
  · exact div_ne_zero (sub_ne_zero.mpr hne.symm) (Complex.ofReal_ne_zero.mpr p.ne')
 rw [←E,Complex.log_exp hz' hz.le]

theorem actual_power_initial{r:ℝ}(p:0<r)(q:r<1)(d:ℝ):
 powerChart d r 0=ᶠ[𝓝 (path r 0)]
   (fun z=>Complex.exp ((d:ℂ)*(Complex.log z-Complex.log (1-z)))):=by
 filter_upwards [initial_log p q] with z hz
 unfold powerChart;rw [hz]

lemma turns_minus(r:ℝ):
 path r (-2*π)=1-r ∧
 lift r (-2*π)=(Real.log r:ℂ)-2*(π:ℂ)*Complex.I:=by
 have E:Complex.exp (((-2*π:ℝ):ℂ)*Complex.I)=1:=by
  rw [show (((-2*π:ℝ):ℂ)*Complex.I)= -(2*(π:ℂ)*Complex.I) by push_cast;ring,
    Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
 constructor
 · unfold path;rw [E,mul_one]
 · unfold lift;push_cast;ring

theorem wound_zero(d r:ℝ):crossedPower d r 0=basePower d r:=by
 unfold crossedPower basePower
 rw [(turns r).1,(turns r).2.2.1]

theorem wound_plus(d r:ℝ):
 crossedPower d r (2*π)=basePower d r*Complex.exp (-((2*π*d:ℝ):ℂ)*Complex.I):=by
 unfold crossedPower basePower
 rw [(turns r).2.1,(turns r).2.2.2,←Complex.exp_add]
 congr 1;push_cast;ring
theorem wound_minus(d r:ℝ):
 crossedPower d r (-2*π)=basePower d r*Complex.exp (((2*π*d:ℝ):ℂ)*Complex.I):=by
 unfold crossedPower basePower
 rw [(turns_minus r).1,(turns_minus r).2,←Complex.exp_add]
 congr 1;push_cast;ring

theorem base_real{r:ℝ}(p:0<r)(q:r<1)(d:ℝ):
 basePower d r=((((1-r)/r)^d:ℝ):ℂ):=by
 have h:0<1-r:=sub_pos.mpr q
 unfold basePower
 rw [show 1-(r:ℂ)=((1-r:ℝ):ℂ) by push_cast;rfl,←Complex.ofReal_log h.le,
  ←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_exp]
 rw [rpow_def_of_pos (div_pos h p),log_div h.ne' p.ne']
 congr 1;ring

theorem phase_average(d:ℝ):
 (Complex.exp (-((2*π*d:ℝ):ℂ)*Complex.I)+
  Complex.exp (((2*π*d:ℝ):ℂ)*Complex.I))/2=(Real.cos (2*π*d):ℂ):=by
 rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
  ←Complex.ofReal_cos,←Complex.ofReal_sin]
 ring

theorem actual_dDisc{r:ℝ}(p:0<r)(q:r<1)(d:ℝ):
 dDisc d r=((2*(Real.sin (π*d))^2*((1-r)/r)^d:ℝ):ℂ):=by
 unfold dDisc
 rw [wound_zero,wound_plus,wound_minus,base_real p q]
 rw [←mul_add,mul_div_assoc,phase_average]
 have Tr:Real.cos (2*π*d)=1-2*(Real.sin (π*d))^2:=by
  rw [show 2*π*d=2*(π*d) by ring,Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq (π*d)]
 rw [Tr]
 push_cast;ring

theorem integer_dDisc_interior{r:ℝ}(p:0<r)(q:r<1):dDisc 2 r=0:=by
 rw [actual_dDisc p q]
 simp [mul_comm π (2:ℝ),Real.sin_two_pi]

#print axioms power_chart_analytic
#print axioms actual_power_initial
#print axioms wound_plus
#print axioms wound_minus
#print axioms actual_dDisc
#print axioms integer_dDisc_interior
end AdS5CFT4.SUSY.LorentzInversion
