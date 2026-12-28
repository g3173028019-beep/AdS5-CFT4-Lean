import AdS5CFT4.Moduli.LocalizedMicrocanonical
import Mathlib.Analysis.Real.Pi.Bounds
/-! The small-energy comparison is a controlled large-N/large-λ
scaling window, not taking a fixed finite-N black hole below its
string or ten-dimensional Planck length. Explicit family k→∞
with N=k⁸ (integer for integer k), λ=k⁶, g_s=1/(4πk²), x=1/k.
Here string/Planck separation follows from exact flux scaling. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real Filter Set
open scoped Topology

def stack(k:ℝ):ℝ:=k^8
def coupling(k:ℝ):ℝ:=k^6
def gsWindow(k:ℝ):ℝ:=1/(4*π*k^2)
def uniformRadius(k:ℝ):ℝ:=1/k
def stringRatio(k:ℝ):ℝ:=1/(k*sqrt k)
def planckC:ℝ:=(π^4/2)^(1/8:ℝ)
def planckRatio(k:ℝ):ℝ:=planckC/k^2

theorem window_flux {k:ℝ}(kp:0<k):4*π*gsWindow k*stack k=coupling k:=by
  unfold gsWindow stack coupling
  field_simp [kp.ne',pi_ne_zero]
theorem exact_string_scale {k:ℝ}(kp:0<k):stringRatio k^4=1/coupling k:=by
  unfold stringRatio coupling
  rw [div_pow,mul_pow,one_pow,show sqrt k^4=(sqrt k^2)^2 by ring,sq_sqrt kp.le]
  ring
theorem planckC_pos:0<planckC:=by unfold planckC;positivity
theorem planckC_pow:planckC^8=π^4/2:=by
  unfold planckC
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤π^4/2)]
  norm_num
theorem exact_planck_scale(k:ℝ):planckRatio k^8=π^4/(2*stack k^2):=by
  unfold planckRatio stack
  rw [div_pow,planckC_pow]
  ring
theorem uniform_over_string {k:ℝ}(kp:0<k):uniformRadius k/stringRatio k=sqrt k:=by
  unfold uniformRadius stringRatio
  field_simp [kp.ne',(sqrt_pos.mpr kp).ne']
theorem uniform_over_planck {k:ℝ}(kp:0<k):uniformRadius k/planckRatio k=k/planckC:=by
  unfold uniformRadius planckRatio
  field_simp [kp.ne',planckC_pos.ne']

theorem matched_larger_small {x:ℝ}(xp:0<x)(x1:x≤1):x<comparisonRadius x:=by
  have e:x^7≤x^2:=by
    rw [show x^7=x^2*x^5 by ring]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ xp.le x1)
  have c:1<matchScale:=by unfold matchScale;nlinarith [pi_gt_three]
  have f:1<matchScale*(1+x^2):=by nlinarith [sq_nonneg x,mul_nonneg matchScale_pos.le (sq_nonneg x)]
  apply (pow_lt_pow_iff_left₀ xp.le (comparisonRadius_pos xp).le (by decide:7≠0)).mp
  rw [comparisonRadius_pow xp]
  exact e.trans_lt (by nlinarith [mul_pos (sq_pos_of_pos xp) (sub_pos.mpr f)])
theorem small_x_window:Tendsto uniformRadius atTop (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · change Tendsto (fun k:ℝ=>1/k) atTop (𝓝 0)
    simpa [one_div] using (tendsto_inv_atTop_zero:Tendsto (fun k:ℝ=>k⁻¹) atTop (𝓝 0))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
    exact one_div_pos.mpr kp
theorem both_horizons_classical:
    Tendsto (fun k=>uniformRadius k/stringRatio k) atTop atTop ∧
    Tendsto (fun k=>uniformRadius k/planckRatio k) atTop atTop ∧
    Tendsto (fun k=>comparisonRadius (uniformRadius k)/stringRatio k) atTop atTop ∧
    Tendsto (fun k=>comparisonRadius (uniformRadius k)/planckRatio k) atTop atTop:=by
  have a:Tendsto (fun k=>uniformRadius k/stringRatio k) atTop atTop:=by
    apply tendsto_sqrt_atTop.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp;exact (uniform_over_string kp).symm
  have b:Tendsto (fun k=>uniformRadius k/planckRatio k) atTop atTop:=by
    have l:=tendsto_id.atTop_mul_const (inv_pos.mpr planckC_pos)
    have l':Tendsto (fun k:ℝ=>k/planckC) atTop atTop:=by simpa [div_eq_mul_inv,id_eq] using l
    apply l'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp;exact (uniform_over_planck kp).symm
  have h:∀ᶠ k:ℝ in atTop,uniformRadius k≤comparisonRadius (uniformRadius k):=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk
    have kp:0<k:=zero_lt_one.trans_le hk
    exact (matched_larger_small (one_div_pos.mpr kp) ((div_le_one kp).mpr hk)).le
  refine ⟨a,b,?_,?_⟩
  · apply tendsto_atTop_mono' _ _ a
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with k hk kp
    exact div_le_div_of_nonneg_right hk (by unfold stringRatio;positivity)
  · apply tendsto_atTop_mono' _ _ b
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with k hk kp
    exact div_le_div_of_nonneg_right hk (by unfold planckRatio;positivity [planckC_pos])
theorem classical_entropy_advantage:Tendsto (fun k=>entropyRatio (uniformRadius k)) atTop atTop:=
  entropy_ratio_infty.comp small_x_window
theorem integer_stack(k:ℕ):stack (k:ℝ)=((k^8:ℕ):ℝ):=by norm_num [stack]
theorem window_coupling_infty:Tendsto coupling atTop atTop:=tendsto_pow_atTop (by decide:6≠0)
theorem window_gs_zero:Tendsto gsWindow atTop (𝓝 0):=by
  have h:=((tendsto_inv_atTop_zero:Tendsto (fun k:ℝ=>k⁻¹) atTop (𝓝 0)).pow 2).const_mul (1/(4*π))
  have L:Tendsto (fun k:ℝ=>1/(4*π)*k⁻¹^2) atTop (𝓝 0):=by simpa using h
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k kp
  unfold gsWindow
  field_simp [kp.ne',pi_ne_zero]
#print axioms exact_string_scale
#print axioms exact_planck_scale
#print axioms both_horizons_classical
#print axioms classical_entropy_advantage
end AdS5CFT4.Moduli.Localized
