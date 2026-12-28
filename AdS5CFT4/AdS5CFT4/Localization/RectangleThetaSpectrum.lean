import AdS5CFT4.Localization.RectangleThetaContinuous
import AdS5CFT4.Localization.RectangleSectorAbsolute
/-! # Actual summability of the entire positive-charge spectrum
The uniformly bounded true Gaussian rectangle amplitude and
the exact finite ordered-factor-pair count give a summable
k² exp(−2πky) bound for every positive height.
-/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open InstantonRectangle

theorem pair_count(k:ℕ):(pairs k).card ≤ k^2:=by
  unfold pairs
  apply (Finset.card_filter_le _ _).trans
  simp [Nat.card_Icc,pow_two]

theorem sector_bound(k:ℕ){Y:ℝ}(Y0:0 < Y):
    |sectorAmplitude k Y| ≤ 150*(k:ℝ)^2:=by
  unfold sectorAmplitude
  calc
    _ ≤ ∑a∈pairs k,|amplitude a.1 a.2 Y|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑a∈pairs k,(150:ℝ):=by
      apply sum_le_sum
      intro a A
      obtain ⟨P,Q,_⟩:=pair_mem A
      have P':(1:ℝ) ≤ (a.1:ℝ):=by exact_mod_cast P
      have Q':(1:ℝ) ≤ (a.2:ℝ):=by exact_mod_cast Q
      apply (amplitude_uniform a.1 a.2 Y (by exact_mod_cast P) (by exact_mod_cast Q) Y0).trans
      apply (div_le_iff₀ (by linarith)).2
      linarith
    _ ≤ _:=by
      simp only [sum_const,nsmul_eq_mul]
      have B:((pairs k).card:ℝ) ≤ (k:ℝ)^2:=by exact_mod_cast pair_count k
      nlinarith

theorem thetaMode_bound(k:ℕ)(K:0 < k)(y:ℝ)(Y:0 < y):
    |thetaMode k y Y| ≤ 150*(k:ℝ)^2*exp (-2*π*y)^k:=by
  rw [←full_rectangle_theta k K y Y,abs_mul,abs_of_pos (exp_pos _)]
  have E:exp (-2*k*(π*y))=exp (-2*π*y)^k:=by rw [←exp_natCast_mul];congr 1;ring
  rw [E,mul_comm]
  exact mul_le_mul_of_nonneg_right (sector_bound k (mul_pos pi_pos Y)) (pow_nonneg (exp_pos _).le _)

theorem thetaMode_summable(y:ℝ)(Y:0 < y):Summable (fun k:ℕ↦thetaMode k y Y):=by
  have P:‖exp (-2*π*y)‖ < 1:=by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),←exp_zero,exp_lt_exp];nlinarith [mul_pos pi_pos Y]
  have S:Summable (fun k:ℕ↦150*(k:ℝ)^2*exp (-2*π*y)^k):=by
    have H:Summable (fun k:ℕ↦(k:ℝ)^2*exp (-2*π*y)^k):=summable_pow_mul_geometric_of_norm_lt_one 2 P
    simpa only [mul_assoc] using H.mul_left 150
  apply (summable_nat_add_iff 1).1
  apply Summable.of_norm_bounded ((summable_nat_add_iff 1).2 S)
  intro k
  rw [Real.norm_eq_abs]
  exact thetaMode_bound (k+1) (by omega) y Y
#print axioms thetaMode_summable
end AdS5CFT4.Localization.RectangleBorel
