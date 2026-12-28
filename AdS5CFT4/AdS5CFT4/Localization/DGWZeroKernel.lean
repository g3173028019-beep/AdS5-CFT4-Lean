import AdS5CFT4.Localization.DGWLattice
import AdS5CFT4.Localization.DGWRadial
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
/-! # Two exact unsubtracted kernel moments and the radial Borel chart
They are needed to compare the horizontal and vertical zero-frequency
orbits; neither a vacuum contact nor a zero constant is imposed by hand. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DGWZeroKernel
open DGWLattice
theorem tail_bound {t : ℝ} (ht : 0≤t) : |B₂ t|≤48/(1+t)^2 := by
  unfold B₂;rw [abs_div,abs_of_pos (by positivity : 0<(1+t)^5)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [←abs_of_pos (by positivity : 0<(1+t)^2),←abs_mul,abs_le]
  constructor <;>apply sub_nonneg.mp <;>ring_nf <;>positivity

theorem int_B : IntegrableOn B₂ (Ioi (0:ℝ)) := by
  apply (integrable_inv_one_add_sq.const_mul (48:ℝ)).integrableOn.mono' mB.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;rw [Real.norm_eq_abs]
  calc
    _ ≤ 48/(1+t)^2 := tail_bound ht.out.le
    _ ≤ 48/(1+t^2) := by gcongr;nlinarith only [ht.out.le]
    _ = _ := by ring

def invShift (t : ℝ) := (1+t)⁻¹
def ant (t : ℝ) := 12*invShift t^4-32*invShift t^3+57/2*invShift t^2-9*invShift t

theorem half_mass : (∫t in Ioi (0:ℝ),B₂ t)=1/2 := by
  have D (x : ℝ) (hx : x∈Ici (0:ℝ)) : HasDerivAt ant (B₂ x) x := by
    have d : 1+x≠0 := by have := hx.out;positivity
    have u := (((hasDerivAt_id' x).const_add 1).inv d)
    apply (((((u.pow 4).const_mul 12).sub ((u.pow 3).const_mul 32)).add ((u.pow 2).const_mul (57/2))).sub (u.const_mul 9)).congr_deriv
    unfold B₂;simp only [Pi.pow_apply,Pi.inv_apply,Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp [d] <;>ring
  have U : Tendsto invShift atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have H := ((((U.pow 4).const_mul 12).sub ((U.pow 3).const_mul 32)).add ((U.pow 2).const_mul (57/2))).sub (U.const_mul 9)
  have E := integral_Ioi_of_hasDerivAt_of_tendsto' D int_B H
  norm_num [ant,invShift] at E;exact E

def primitive (r : ℝ) := 6*r^3*(1-r^2)/(1+r^2)^4
theorem primitive_deriv (r : ℝ) : HasDerivAt primitive (2*B₂ (r^2)) r := by
  have I := hasDerivAt_id' r
  have den := ((I.pow 2).const_add 1).pow 4
  have num := (((I.pow 3).const_mul 6).mul ((hasDerivAt_const r (1:ℝ)).sub (I.pow 2)))
  apply (num.div den (by change (1+r^2)^4≠0;positivity)).congr_deriv;unfold B₂
  simp only [Pi.pow_apply,Pi.sub_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one];field_simp [(by positivity : 1+r^2≠0)] <;>ring

theorem primitive_decay : Tendsto primitive atTop (𝓝 0) := by
  have V : Tendsto (fun x : ℝ ↦1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have H := (((V.pow 5).sub (V.pow 3)).const_mul (6:ℝ)).div (((V.pow 2).add_const 1).pow 4) (by norm_num : (0^2+1:ℝ)^4≠0)
  norm_num at H
  apply H.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change 6*((r^5)⁻¹-(r^3)⁻¹)/((r^2)⁻¹+1)^4=primitive r
  unfold primitive;field_simp [hr.ne',(show r^2+1≠0 by positivity),(show 1+r^2≠0 by positivity)] <;>ring

theorem b_square_i : Integrable (fun r : ℝ ↦B₂ (r^2)) := by
  apply (integrable_inv_one_add_sq.const_mul (48:ℝ)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
  filter_upwards with r;rw [Real.norm_eq_abs];apply (tail_bound (sq_nonneg r)).trans
  rw [←div_eq_mul_inv];gcongr;nlinarith only [sq_nonneg r,sq_nonneg (r^2)]

theorem square_chart (f : ℝ→ℝ) : (∫t in Ioi (0:ℝ),f t/sqrt t)=∫r in Ioi (0:ℝ),2*f (r^2) := by
  have h := integral_comp_rpow_Ioi (fun t:ℝ ↦f t/sqrt t) (p:=(2:ℝ)) (by norm_num)
  rw [←h];apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
  norm_num [sqrt_sq hr.out.le,smul_eq_mul];field_simp [hr.out.ne'] <;>ring
theorem no_half_weight : (∫ t in Ioi (0:ℝ),B₂ t/sqrt t)=0 := by
  rw [square_chart]
  have D := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun x _ ↦primitive_deriv x) ((b_square_i.const_mul 2).integrableOn) primitive_decay
  simpa [primitive] using D

#print axioms half_mass
#print axioms no_half_weight
end AdS5CFT4.Localization.DGWZeroKernel
