import AdS5CFT4.Localization.PlanarDefect

/-! # The strong-coupling and large-N limits do not commute naively
Hold N fixed and let λ increase directly in the finite Laguerre integral:
the U(N) log/λ slope is 1/(8N); projecting out the Gaussian center changes
it to (N−1)/(8N²). This is not the planar disk √λ law. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.FixedRankWilson

private theorem poly_bounds {N : ℕ} (hN : 0<N) {z : ℝ} (hz : 1≤z) :
    1≤associatedAtNeg N z ∧ associatedAtNeg N z≤associatedAtNeg N 1*z^N := by
  have hz0 : 0≤z := le_trans zero_le_one hz
  constructor
  · have a : (N:ℝ)≤associatedAtNeg N z := by
      have lim := Finset.single_le_sum (s:=range N) (f:=fun k ↦ (N.choose (k+1):ℝ)*z^k/k.factorial)
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr hN)
      simpa [associatedAtNeg] using lim
    exact le_trans (by exact_mod_cast hN : (1:ℝ)≤N) a
  · simp only [associatedAtNeg,one_pow,mul_one,Finset.sum_mul]
    apply sum_le_sum
    intro k hk
    have h := pow_le_pow_right₀ hz (Finset.mem_range.mp hk).le
    have p : (0:ℝ)≤(N.choose (k+1):ℝ)/(k.factorial:ℝ) := by positivity
    apply (show (N.choose (k+1):ℝ)*z^k/k.factorial=((N.choose (k+1):ℝ)/(k.factorial:ℝ))*z^k by ring).le.trans
    exact mul_le_mul_of_nonneg_left h p

theorem finite_polynomial_log (N : ℕ) (hN : 0<N) :
    Tendsto (fun z : ℝ ↦ log (associatedAtNeg N z)/z) atTop (𝓝 0) := by
  have HP := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hb := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (log (associatedAtNeg N 1))).add (HP.const_mul (N:ℝ))
  simp only [mul_zero,add_zero] at hb
  apply squeeze_zero' _ _ hb
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
    exact div_nonneg (log_nonneg (poly_bounds hN hz).1) (le_trans zero_le_one hz)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with z hz
    have hz' := lt_of_lt_of_le zero_lt_one hz
    have e := log_le_log (assoc_positive hN hz'.le) (poly_bounds hN hz).2
    rw [log_mul (assoc_positive hN zero_le_one).ne' (pow_pos hz' _).ne',log_pow] at e
    exact (div_le_div_of_nonneg_right e hz'.le).trans_eq (by change _ = _+ (N:ℝ)*(log z/z);ring)

theorem finite_SU_strong (N : ℕ) (hN : 0<N) :
    Tendsto (fun lam : ℝ ↦ log (circleSU N lam)/lam) atTop (𝓝 (((N:ℝ)-1)/(8*N^2))) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have H := ((finite_polynomial_log N hN).comp
    (tendsto_id.atTop_div_const (show (0:ℝ)<4*N by positivity))).div_const (4*(N:ℝ))
  have J := (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (log (N:ℝ))
  have P := (tendsto_const_nhds (x:=((N:ℝ)-1)/(8*N^2))).add (H.sub J)
  simp only [zero_div,mul_zero,sub_zero,add_zero] at P
  apply P.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hl
  rw [circleSU_eq hN lam hl.le,log_mul (exp_pos _).ne' (sourceLoop_positive hN (by positivity)).ne',
    sourceLoop]
  simp only [log_exp]
  rw [log_div (mul_pos (exp_pos _) (assoc_positive hN (by positivity))).ne' hn.ne',
    log_mul (exp_pos _).ne' (assoc_positive hN (by positivity)).ne',log_exp]
  dsimp only [Function.comp_apply,id_eq]
  field_simp [hn.ne',hl.ne']
  <;> ring

#print axioms finite_SU_strong
end AdS5CFT4.Localization.FixedRankWilson
