import Mathlib.Analysis.Calculus.Deriv.Slope
/-! Extracted exact generic slope lemma from the archived TimelikeCuspLimits;
separating it avoids compiling unrelated diagrams to recover the BMN limit. -/
namespace AdS5CFT4.Perturbative.SharedSlope
open Filter Set Real
open scoped Topology
theorem slope_pos (f : ℝ→ℝ) {a : ℝ} (h : HasDerivAt f a 0) (z : f 0=0) :
    Tendsto (fun x=>f x/x) (𝓝[>] (0:ℝ)) (𝓝 a) :=by
  simpa only [zero_add,z,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using h.tendsto_slope_zero_right
end AdS5CFT4.Perturbative.SharedSlope
