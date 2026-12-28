import AdS5CFT4.Protected.PlanarExtremal
import Mathlib.Analysis.Real.Sqrt

/-! # The coefficient of the O(1/N) protected 2,k,k+2 matrix correlator
Use the actual finite-rank two-point integral of each external trace, not only
its leading N^k term, to normalize. At fixed k≥2 we prove the full limit
N C_{2,k,k+2}→√(2k(k+2)). No extrapolation to k of order N, nonextremal
R-polarizations, nonrenormalization in an interacting theory or bulk cubic
action is included in this normalization calculation. -/
noncomputable section
namespace AdS5CFT4.Protected.TraceSplit
open Filter
open scoped Topology

def normSq (N j : ℕ) : ℝ := (Gaussian.inner (tr N j) (tr N j)).re
def extNorm (N k : ℕ) : ℝ := Real.sqrt (normSq N 2 * normSq N k * normSq N (k+2))
def unitOPE (N k : ℕ) : ℂ := Gaussian.inner (tr N 2*tr N k) (tr N (k+2)) / extNorm N k

theorem norm_nonnegative (N j : ℕ) : 0≤normSq N j := by
  rw [normSq,Gaussian.inner_norm,Complex.ofReal_re]
  positivity

theorem separate_norms (N k : ℕ) :
    extNorm N k = Real.sqrt (normSq N 2) * Real.sqrt (normSq N k) * Real.sqrt (normSq N (k+2)) := by
  rw [extNorm,Real.sqrt_mul (mul_nonneg (norm_nonnegative _ _) (norm_nonnegative _ _)),
    Real.sqrt_mul (norm_nonnegative _ _)]

theorem norm_limit (k : ℕ) (hk : 2≤k) :
    Tendsto (fun N : ℕ => normSq N k / (N:ℝ)^k) atTop (𝓝 (k:ℝ)) := by
  have h := (Complex.continuous_re.tendsto (k:ℂ)).comp (normalized_single k hk)
  change Tendsto (fun N : ℕ => (Gaussian.inner (tr N k) (tr N k) / (N:ℂ)^k).re) _ _ at h
  simpa only [←Complex.ofReal_natCast,←Complex.ofReal_pow,Complex.div_ofReal_re,
    Complex.ofReal_re,normSq] using h

private theorem norm_factor (k N : ℕ) :
    Real.sqrt (normSq N 2 /(N:ℝ)^2 * (normSq N k / (N:ℝ)^k) *
             (normSq N (k+2) / (N:ℝ)^(k+2))) =
        extNorm N k / (N:ℝ)^(k+2) := by
  rw [div_mul_div_comm,div_mul_div_comm]
  rw [show (N:ℝ)^2*(N:ℝ)^k*(N:ℝ)^(k+2) = ((N:ℝ)^(k+2))^2 by
    rw [←pow_add,←pow_add,←pow_mul];congr 1;omega]
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rfl

/-- With actual finite-N external norms, not a genus-counting ansatz. -/
theorem unitOPE_limit (k : ℕ) (hk : 2≤k) :
    Tendsto (fun N : ℕ => (N:ℂ)*unitOPE N k) atTop
      (𝓝 (Real.sqrt (2*(k:ℝ)*(k+2)):ℂ)) := by
  let c : ℝ := 2*(k:ℝ)*(k+2)
  have kr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hc : 0<c := mul_pos (mul_pos (by norm_num) kr) (by linarith)
  have h₀ := ((norm_limit 2 (by omega)).mul (norm_limit k hk)).mul (norm_limit (k+2) (by omega))
  have s := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp h₀)
  have hs : Tendsto (fun N : ℕ => ((extNorm N k/(N:ℝ)^(k+2):ℝ):ℂ)) atTop (𝓝 (Real.sqrt c:ℂ)) := by
    simpa only [Function.comp_def,norm_factor,Nat.cast_ofNat,Nat.cast_add,c] using s
  have cn : ((Real.sqrt c:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have h := (planar_extremal k hk).div hs cn
  have eqtarget : 2*(k:ℂ)*(k+2)/(Real.sqrt c:ℂ) = (Real.sqrt c:ℂ) := by
    rw [div_eq_iff cn,←Complex.ofReal_mul,Real.mul_self_sqrt hc.le];push_cast [c];ring
  rw [eqtarget] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
  simp only [Pi.div_apply,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,unitOPE,
    div_div_eq_mul_div]
  by_cases hz : ((extNorm N k:ℝ):ℂ)=0
  · simp [hz]
  · field_simp [hn,hz]
    ring

end AdS5CFT4.Protected.TraceSplit
#print axioms AdS5CFT4.Protected.TraceSplit.unitOPE_limit
