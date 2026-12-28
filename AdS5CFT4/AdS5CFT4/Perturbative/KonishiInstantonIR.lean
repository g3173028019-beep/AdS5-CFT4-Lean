import AdS5CFT4.Perturbative.KonishiInstantonScale
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Large-size tail of the same full Konishi integral is actually integrable
The finite upper size cutoff was used only to isolate the UV log.
The remaining integral over all large sizes is proved finite and hence
does not affect its coefficient.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiInstanton
open Real MeasureTheory Filter Set
open AdS5CFT4.Protected.Witten (E4)
open AdS5CFT4.Protected.Witten.MaxwellSource (scalar radial_mass scalarL1)
open scoped Topology

theorem large_den (r : ℝ) (y x : E4) : 2*r^12≤den r y x := by
  have A (v : E4) : r^2≤D r v := by unfold D;linarith [sq_nonneg ‖v‖]
  have B (v : E4) : r^12≤(D r v)^6 := by
    rw [show r^12=(r^2)^6 by ring]
    exact pow_le_pow_left₀ (by positivity) (A v) _
  unfold den
  linarith [B x,B (x-y)]

theorem large_mass {r : ℝ} (hr : 0<r) {y : E4} (hy : y≠0) :
    ‖massProfile y r‖≤(π^2/20)/r^12 := by
  have B (u : E4) : ‖scaled r y u‖≤scalar 6 u/(2*r^12) := by
    have hn : 0≤scaled r y u :=
      div_nonneg (by unfold scalar;positivity) (den_pos r hy _).le
    rw [Real.norm_eq_abs,abs_of_nonneg hn,scaled]
    exact div_le_div_of_nonneg_left (by unfold scalar;positivity) (by positivity) (large_den _ _ _)
  have H := norm_integral_le_of_norm_le
    ((scalarL1 6 (by norm_num)).div_const (2*r^12)) (ae_of_all _ B)
  rw [integral_div,radial_mass 6 (by norm_num)] at H
  unfold massProfile
  rw [norm_mul,Real.norm_eq_abs (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _≤2*((π^2/((6:ℝ)-1)/(6-2))/(2*r^12)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      convert H using 1 <;> ring
    _=_ := by field_simp [hr.ne'] <;>ring

theorem actual_IR_integrable {y : E4} (hy : y≠0) :
    IntegrableOn (fun r:ℝ=>(∫ x:E4,full r y x)/r) (Ioi 1) := by
  have H : IntegrableOn (fun r:ℝ=> (π^2/20)*r^(-13:ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  have M : IntegrableOn (fun r:ℝ=>massProfile y r/r) (Ioi 1) := by
    apply H.mono' ((mass_continuous hy).measurable.div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with r hr
    have hp : 0<r := zero_lt_one.trans hr
    change ‖massProfile y r/r‖≤(π^2/20)*r^(-13:ℝ)
    rw [norm_div,Real.norm_eq_abs r,abs_of_pos hp]
    calc _≤((π^2/20)/r^12)/r := div_le_div_of_nonneg_right (large_mass hp hy) hp.le
         _=_ := by rw [Real.rpow_neg hp.le,Real.rpow_ofNat];field_simp [hp.ne'] <;> ring
  apply M.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with r hr
  rw [full_mass (zero_lt_one.trans hr) hy]
  rfl

theorem all_sizes_logarithm {y : E4} (hy : y≠0) :
    Tendsto (fun T:ℝ=>(cutoff y T+∫ r in Ioi (1:ℝ),(∫ x:E4,full r y x)/r)/T)
      atTop (𝓝 (π^2/(10*‖y‖^12))) := by
  have E : Tendsto (fun T:ℝ=>(∫ r in Ioi (1:ℝ),(∫ x:E4,full r y x)/r)/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  convert (actual_cutoff_logarithm hy).add E using 1
  · funext T
    ring
  · ring

#print axioms actual_IR_integrable
#print axioms all_sizes_logarithm
end AdS5CFT4.Perturbative.KonishiInstanton
