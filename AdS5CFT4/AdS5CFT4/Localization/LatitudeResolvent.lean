import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
/-! # True half-line resolvent integrals of the latitude phase spectrum
Degenerate masses are included, not removed as a measure-zero set in c. -/
open Filter Real MeasureTheory Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeResolvent
def den (s p : ℝ) := 1/(p^2+s^2)
def K (x y p : ℝ) := (2/π)*p^2*den x p*den y p
private def prim (s p : ℝ) := arctan (p/s)/s
private theorem pder {s : ℝ} (h : 0<s) (p : ℝ) : HasDerivAt (prim s) (den s p) p := by
  apply (((Real.hasDerivAt_arctan _).comp p ((hasDerivAt_id' p).div_const s)).div_const s).congr_deriv
  unfold den;field_simp [h.ne', show 1+(p/s)^2≠0 by positivity] <;> ring
private theorem ptop {s : ℝ} (h : 0<s) :
    Tendsto (prim s) atTop (𝓝 (π/2/s)) :=
  ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (tendsto_id.atTop_div_const h)).div_const s
theorem den_int {s : ℝ} (h : 0<s) : IntegrableOn (den s) (Ioi 0) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (fun p _ ↦pder h p) (fun p _ ↦by unfold den;positivity) (ptop h)
theorem den_val {s : ℝ} (h : 0<s) : (∫ p in Ioi (0:ℝ), den s p)=π/(2*s) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun p _ ↦pder h p) (den_int h) (ptop h)]
  simp [prim];ring
theorem k_pos {x y : ℝ} (hx : 0<x) (hy : 0<y) (p : ℝ) : 0≤K x y p := by unfold K den; positivity
theorem k_int {x y : ℝ} (hx : 0<x) (hy : 0<y) : IntegrableOn (K x y) (Ioi 0) := by
  apply ((den_int hy).const_mul (2/π)).mono' (by unfold K den;fun_prop)
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (k_pos hx hy p)]
  unfold K den
  have D : 0<p^2+x^2 := by positivity
  have P : 0<p^2+y^2 := by positivity
  field_simp [D.ne',P.ne',pi_ne_zero];nlinarith [sq_nonneg x]
private theorem rat_zero {x : ℝ} (hx : 0<x) : Tendsto (fun p : ℝ ↦ p/(p^2+x^2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun p : ℝ ↦1/p) atTop (𝓝 0) by simpa [one_div] using tendsto_inv_atTop_zero (𝕜:=ℝ)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp;positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
    apply (div_le_div_iff₀ (by positivity) hp).mpr; nlinarith [sq_nonneg x]
private theorem k_diag {x : ℝ} (hx : 0<x) : (∫ p in Ioi (0:ℝ), K x x p)=1/(2*x) := by
  let G:=fun p : ℝ ↦ (prim x p - p/(p^2+x^2))/π
  have der (p : ℝ) : HasDerivAt G (K x x p) p := by
    have D : p^2+x^2≠0 := by positivity
    have R := (hasDerivAt_id' p).div (((hasDerivAt_id' p).pow 2).add_const (x^2)) D
    apply (((pder hx p).sub R).div_const π).congr_deriv
    unfold K den;simp only [Pi.pow_apply];field_simp [D,pi_ne_zero];ring
  have top := ((ptop hx).sub (rat_zero hx)).div_const π
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun p _ ↦der p) (k_int hx hx) top]
  simp [G,prim];field_simp [pi_ne_zero]
theorem k_val {x y : ℝ} (hx : 0<x) (hy : 0<y) : (∫ p in Ioi (0:ℝ), K x y p)=1/(x+y) := by
  by_cases E : x=y
  · subst y;rw [k_diag hx];ring
  have M : x^2-y^2≠0 := by intro e;apply E;nlinarith [sq_nonneg (x-y),mul_self_inj_of_nonneg hx.le hy.le]
  have A (p : ℝ) : K x y p=(2/π/(x^2-y^2))*(x^2*den x p-y^2*den y p) := by
    unfold K den;field_simp [M,pi_ne_zero,show p^2+x^2≠0 by positivity,show p^2+y^2≠0 by positivity];ring
  rw [funext A,integral_const_mul,integral_sub ((den_int hx).const_mul _) ((den_int hy).const_mul _),
    integral_const_mul,integral_const_mul,den_val hx,den_val hy]
  field_simp [M,pi_ne_zero,hx.ne',hy.ne',show x+y≠0 by positivity];ring
#print axioms k_val
end AdS5CFT4.Localization.LatitudeResolvent

