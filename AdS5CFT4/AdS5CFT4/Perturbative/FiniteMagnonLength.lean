import AdS5CFT4.Perturbative.FiniteMagnonLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Actual radial period diverges in the infinite-size limit.
A logarithmic lower bound on the original inverse-speed integral suffices.
No assumed elliptic K asymptotic, no interchange of a divergent integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnon
open Real Filter Set MeasureTheory
open scoped Topology Interval
set_option linter.unusedSimpArgs false
namespace Params
variable (p : Params)
def aroot := Real.sqrt (lower p.w)
theorem aroot_pos : 0<p.aroot:=Real.sqrt_pos.2 p.order.1

theorem qz_upper_half (q : ℝ) (hq : q∈Icc (0:ℝ) (π/2)) :
    p.qz q≤p.aroot+(π/2-q) := by
  have t:0≤π/2-q:=sub_nonneg.mpr hq.2
  have cs:0≤cos q:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [hq.1,Real.pi_pos],hq.2⟩
  have cb:cos q≤π/2-q:=by rw [←Real.sin_pi_div_two_sub];exact Real.sin_le t
  have ce:=pow_le_pow_left₀ cs cb 2
  have d:upper p.v p.w-lower p.w≤1:=by linarith [p.order.1,p.order.2.1,p.order.2.2]
  have D:=mul_le_mul_of_nonneg_right d (sq_nonneg (cos q))
  have eq:p.qz q^2=lower p.w+(upper p.v p.w-lower p.w)*cos q^2:=by
    rw [p.qz_sq];linear_combination -(upper p.v p.w-lower p.w)*(Real.sin_sq_add_cos_sq q)
  have z:p.qz q^2≤(p.aroot+(π/2-q))^2:=by
    rw [eq]
    nlinarith [Real.sq_sqrt p.order.1.le,mul_nonneg p.aroot_pos.le t,show p.aroot^2=lower p.w from Real.sq_sqrt p.order.1.le]
  rw [←Real.sqrt_sq (p.qz_bounds q).1.le,←Real.sqrt_sq (add_nonneg p.aroot_pos.le t)]
  exact Real.sqrt_le_sqrt z

def lowerRate (q : ℝ) := (p.aroot+|π/2-q|)⁻¹
def logBound := Real.log (p.aroot+π/2)-Real.log p.aroot

theorem lower_integral : (∫ q in 0..π/2,p.lowerRate q)=p.logBound := by
  have C:Continuous p.lowerRate:=by
    unfold lowerRate
    exact (continuous_const.add (continuous_const.sub continuous_id).abs).inv₀ (fun x=>(add_pos_of_pos_of_nonneg p.aroot_pos (abs_nonneg (π/2-x))).ne')
  have J (q : ℝ) (hq:q∈uIcc (0:ℝ) (π/2)) :
      HasDerivAt (fun x=> -Real.log (p.aroot+π/2-x)) (p.lowerRate q) q := by
    rw [uIcc_of_le (by positivity : (0:ℝ)≤π/2)] at hq
    have a:0<p.aroot+π/2-q:=by linarith [p.aroot_pos,hq.2]
    have H:=((Real.hasDerivAt_log a.ne').comp q ((hasDerivAt_id q).const_sub (p.aroot+π/2))).neg
    apply H.congr_deriv
    simp [lowerRate,abs_of_nonneg (sub_nonneg.mpr hq.2)]
    congr 1 <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt J (C.intervalIntegrable _ _)]
  simp [logBound] <;> ring

theorem half_log_lower : p.logBound≤p.halfPeriod := by
  have C:Continuous p.lowerRate:=by
    unfold lowerRate
    exact (continuous_const.add (continuous_const.sub continuous_id).abs).inv₀ (fun x=>(add_pos_of_pos_of_nonneg p.aroot_pos (abs_nonneg (π/2-x))).ne')
  have Z:Continuous (fun q=> (p.qz q)⁻¹):=p.qz_cont.inv₀ (fun q=>(p.qz_bounds q).1.ne')
  rw [←p.lower_integral]
  have H:=intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=π/2)
    (by positivity) (C.intervalIntegrable _ _) (Z.intervalIntegrable _ _) (fun q hq=>by
      rw [lowerRate,abs_of_nonneg (sub_nonneg.mpr hq.2)]
      exact (inv_le_inv₀ (add_pos_of_pos_of_nonneg p.aroot_pos (sub_nonneg.mpr hq.2)) (p.qz_bounds q).1).mpr (p.qz_upper_half q hq))
  have N:0≤∫ q in π/2..π,(p.qz q)⁻¹:=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun q _=>inv_nonneg.mpr (p.qz_bounds q).1.le)
  have E:=intervalIntegral.integral_add_adjacent_intervals (Z.intervalIntegrable (μ:=volume) 0 (π/2)) (Z.intervalIntegrable (μ:=volume) (π/2) π)
  change _≤∫ q in 0..π,(p.qz q)⁻¹
  linarith

theorem logBound_nonneg : 0≤p.logBound:=sub_nonneg.mpr (Real.log_le_log p.aroot_pos (by linarith [Real.pi_pos]))

end Params
variable {v:ℝ} (V:0<v) (W:v<1)
local notation "P" => family v V W
theorem ar_root_limit : Tendsto (fun n=>(P n).aroot) atTop (𝓝 0) :=by simpa [Params.aroot] using (lower_limit V W).sqrt
theorem log_bound_diverges : Tendsto (fun n=>(P n).logBound) atTop atTop := by
  have A:=ar_root_limit V W
  have AP:Tendsto (fun n=>(P n).aroot) atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨A,Eventually.of_forall (fun n=>(P n).aroot_pos)⟩
  have M:=Real.tendsto_log_nhdsGT_zero.comp AP
  have L:Tendsto (fun n=>Real.log ((P n).aroot+π/2)) atTop (𝓝 (Real.log (π/2))):=by
    apply (Real.continuousAt_log (by positivity : (π/2:ℝ)≠0)).tendsto.comp
    simpa using A.add_const (π/2)
  apply tendsto_atTop.2
  intro b
  filter_upwards [L.eventually_const_lt (show Real.log (π/2)-1<Real.log (π/2) by linarith),
      (tendsto_atBot.1 M) (Real.log (π/2)-1-b)] with n h1 h2
  unfold Params.logBound
  change Real.log ((P n).aroot)≤_ at h2
  linarith

theorem length_diverges : Tendsto (fun n=>(P n).length) atTop atTop := by
  apply tendsto_atTop_mono _ ((log_bound_diverges V W).const_mul_atTop (show 0<c v/2 by unfold c;linarith [cpos V W]))
  intro n
  let p:=P n
  have hw:0<p.w:=p.wpos
  have h2:p.w≤2:=omega_le_two V W n
  have ec:c v/2≤c p.v/p.w:=by
    change c p.v/2≤c p.v/p.w
    exact div_le_div_of_nonneg_left p.cpos.le hw h2
  calc
    c v/2*p.logBound≤(c p.v/p.w)*p.logBound:=mul_le_mul_of_nonneg_right ec p.logBound_nonneg
    _≤(c p.v/p.w)*p.halfPeriod:=mul_le_mul_of_nonneg_left p.half_log_lower (div_nonneg p.cpos.le hw.le)
    _=p.length:=by unfold Params.length rate;field_simp [p.cpos.ne',hw.ne']

end AdS5CFT4.Perturbative.FiniteMagnon
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.length_diverges
