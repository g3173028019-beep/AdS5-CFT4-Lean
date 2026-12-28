import AdS5CFT4.Protected.CommonKernelMass
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Actual four-dimensional Dirichlet boundary recovery of the AdS₅ kernel
Independent boundary-source test using the 4d normalizing mass, not the
3d coefficient or the integer degree of a Young diagram. The strict Δ>2
condition excludes Δ=2, where BF data must be treated separately. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten
open MeasureTheory Filter Bornology
open scoped Topology
abbrev E4 := E 4
private theorem rank_E4 : Module.finrank ℝ E4 = 4 := by simp [E4,E]
def scalarBulkKernel (d z : ℝ) (x y : E4) := (z/(dist x y^2+z^2))^d
def unitShape (d : ℝ) (x : E4) := kernelShape 4 d x / kernelMass 4 d
theorem kernelMass_pos {d : ℝ} (hd : 2 < d) : 0 < kernelMass 4 d := by
  have hpos (v : E4) : 0 < kernelShape 4 d v := Real.rpow_pos_of_pos (by positivity) _
  have hc : Continuous (kernelShape 4 d) := by
    change Continuous (fun v : E4 => (1+‖v‖^2)^(-d))
    exact (continuous_const.add (continuous_norm.pow 2)).rpow_const (fun v => Or.inl (show (1 : ℝ)+‖v‖^2 ≠ 0 by positivity))
  exact integral_pos_of_integrable_nonneg_ne_zero hc (kernelShape_integrable 4 (by norm_num; linarith))
    (fun v => (hpos v).le) (hpos 0).ne'

theorem unitShape_integral {d : ℝ} (hd : 2 < d) : (∫ v : E4, unitShape d v) = 1 := by
  simp only [unitShape, integral_div]
  exact div_self (kernelMass_pos hd).ne'

/-- The correctly rescaled kernel density for a boundary source. -/
def boundaryPeak (d z : ℝ) (x y : E4) : ℝ :=
  z^(d-4) * scalarBulkKernel d z x y / kernelMass 4 d

/-- Exact scale/translation identity, valid before taking z→0. -/
theorem boundaryPeak_dilation (d : ℝ) {z : ℝ} (hz : 0 < z) (x y : E4) :
    boundaryPeak d z x y = (z⁻¹)^4*unitShape d (z⁻¹ • (x-y)) := by
  let r := ‖x-y‖
  have hab : z / (r^2+z^2) = z⁻¹*(1+(z⁻¹*r)^2)⁻¹ := by
    have h1 : 0 < r^2+z^2 := by positivity
    have h2 : 0 < 1+(z⁻¹*r)^2 := by positivity
    field_simp
    ring
  have hscale : z^(d-4) * (z⁻¹)^d = (z⁻¹)^4 := by
    rw [←Real.rpow_neg_eq_inv_rpow, ←Real.rpow_add hz,
      show d-4 + -d = -(4:ℝ) by ring, Real.rpow_neg hz.le]
    norm_num
  have hs : 0 ≤ 1+(z⁻¹*r)^2 := by positivity
  unfold boundaryPeak unitShape kernelShape
  rw [scalarBulkKernel, dist_eq_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hz)]
  change z^(d-4)*(z/(r^2+z^2))^d/kernelMass 4 d =
      (z⁻¹)^4*((1+(z⁻¹*r)^2)^(-d)/kernelMass 4 d)
  rw [hab, Real.mul_rpow (inv_nonneg.mpr hz.le) (inv_nonneg.mpr hs),
    ←mul_assoc, hscale, ←Real.rpow_neg_eq_inv_rpow]
  ring

/-- The density has exactly unit mass at every strictly positive depth. -/
theorem boundaryPeak_integral {d z : ℝ} (hd : 2 < d) (hz : 0 < z) (x : E4) :
    (∫ y : E4, boundaryPeak d z x y) = 1 := by
  simp_rw [boundaryPeak_dilation d hz]
  rw [integral_const_mul,
    integral_sub_left_eq_self (fun y : E4 => unitShape d (z⁻¹ • y)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume (unitShape d) hz.le, rank_E4,
    unitShape_integral hd]
  simp [hz.ne', smul_eq_mul]

private theorem unitShape_tail {d : ℝ} (hd : 2 < d) :
    Tendsto (fun v : E4 => ‖v‖^(Module.finrank ℝ E4) * unitShape d v)
      (cobounded E4) (𝓝 0) := by
  have hnorm : Tendsto (fun v : E4 => ‖v‖) (cobounded E4) atTop := tendsto_norm_cobounded_atTop
  have ht : Tendsto (fun v : E4 => ‖v‖ ^ (-(2*d-4))) (cobounded E4) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < 2*d-4 by linarith)).comp hnorm
  have hraw : Tendsto (fun v : E4 => ‖v‖^4 * kernelShape 4 d v) (cobounded E4) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun v => mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _))) ?_ ht
    filter_upwards [hnorm.eventually_gt_atTop 0] with v hv
    have hle := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hv) (show ‖v‖^2 ≤ 1+‖v‖^2 by linarith)
      (show -d ≤ 0 by linarith)
    calc
      _ ≤ ‖v‖^4 * (‖v‖^2)^(-d) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖v‖^(4:ℝ)*‖v‖^((2:ℝ)*(-d)) := by rw [Real.rpow_mul hv.le]; norm_num
      _ = _ := by rw [←Real.rpow_add hv]; congr 1; ring
  rw [rank_E4]
  have h := hraw.div_const (kernelMass 4 d)
  simpa only [unitShape, mul_div_assoc, zero_div] using h

/-- Distributional source condition, in a form stronger than testing
against compactly supported smooth functions: every L¹ source continuous at
the chosen point is reconstructed there by the normalized bulk kernel. -/
theorem boundary_source_recovered {d : ℝ} (hd : 2 < d) {f : E4 → ℝ} {x : E4}
    (hf : Integrable f) (hfx : ContinuousAt f x) :
    Tendsto (fun z : ℝ => ∫ y : E4, boundaryPeak d z x y * f y)
      (𝓝[>] 0) (𝓝 (f x)) := by
  have hn (v : E4) : 0 ≤ unitShape d v :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (kernelMass_pos hd).le
  have h := tendsto_integral_comp_smul_smul_of_integrable' hn (unitShape_integral hd)
    (unitShape_tail hd) hf hfx
  refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply, boundaryPeak_dilation d (show 0 < z from hz), rank_E4, smul_eq_mul]


/-- This prefactor multiplies (z/(z²+|x−y|²))^Δ to give the normalized solution. -/
theorem source_prefactor {d : ℝ} (hd : 2<d) :
    (kernelMass 4 d)⁻¹=(d-1)*(d-2)/Real.pi^2 := by rw [mass_four hd,inv_div]

end AdS5CFT4.Protected.Witten
#print axioms AdS5CFT4.Protected.Witten.boundary_source_recovered
#print axioms AdS5CFT4.Protected.Witten.source_prefactor
