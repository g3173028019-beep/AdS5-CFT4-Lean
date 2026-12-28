import AdS5CFT4.Moduli.LocalizedMicrocanonical
import Mathlib.Analysis.Real.Pi.Bounds
/-! Scope guard for the known numerical localized-vs-uniform
first-order transition. The bare flat comparator, if extrapolated
mathematically to all energies against the exact uniform branch,
actually has no equality crossing. Therefore its asymptotic
success cannot locate the physical finite-energy IIB transition. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real Set

def flatComparisonPower(t:ℝ):ℝ:=(1+t)^16/t^5
theorem flatComparisonPower_jet {t:ℝ}(tp:0<t):
    HasDerivAt flatComparisonPower ((1+t)^15/t^6*(11*t-5)) t:=by
  apply ((((hasDerivAt_id t).const_add 1).pow 16).div (hasDerivAt_pow 5 t) (pow_ne_zero 5 tp.ne')).congr_deriv
  simp only [id_eq,Pi.pow_apply]
  field_simp [tp.ne'];ring
theorem flatComparisonPower_min {t:ℝ}(tp:0<t):
    flatComparisonPower (5/11)≤flatComparisonPower t:=by
  by_cases h:t≤(5/11:ℝ)
  · have ant:StrictAntiOn flatComparisonPower (Ioc (0:ℝ) (5/11)):=by
      apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      · intro x hx;exact (flatComparisonPower_jet hx.1).continuousAt.continuousWithinAt
      · intro x hx;rw [interior_Ioc] at hx
        rw [(flatComparisonPower_jet hx.1).deriv]
        exact mul_neg_of_pos_of_neg (by positivity [hx.1]) (by linarith [hx.2])
    exact ant.antitoneOn ⟨tp,h⟩ ⟨by norm_num,le_rfl⟩ h
  · have ht:(5/11:ℝ)<t:=lt_of_not_ge h
    have inc:StrictMonoOn flatComparisonPower (Ici (5/11:ℝ)):=by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · intro x hx;exact (flatComparisonPower_jet ((by norm_num : (0:ℝ)<5/11).trans_le hx)).continuousAt.continuousWithinAt
      · intro x hx;rw [interior_Ici] at hx
        change (5/11:ℝ)<x at hx
        have xp:0<x:=(by norm_num : (0:ℝ)<5/11).trans hx
        rw [(flatComparisonPower_jet xp).deriv]
        exact mul_pos (by positivity) (by linarith)
    exact inc.monotoneOn (by simp) ht.le ht.le

theorem formal_flat_ratio_power14 {x:ℝ}(xp:0<x):
    entropyRatio x^14=ratioPowerConst^2*flatComparisonPower (x^2):=by
  rw [show entropyRatio x^14=(entropyRatio x^7)^2 by ring,ratio_exact_power xp]
  unfold flatComparisonPower
  field_simp [xp.ne'] <;>ring
theorem formal_flat_min_bound:1<ratioPowerConst^2*flatComparisonPower (5/11):=by
  have e:ratioPowerConst=6561*105*π/268435456:=by
    unfold ratioPowerConst matchScale
    field_simp [pi_ne_zero]
    ring
  rw [e]
  unfold flatComparisonPower
  have h:9<π^2:=by nlinarith [pi_gt_three,mul_pos (sub_pos.mpr pi_gt_three) (by positivity : 0<π+3)]
  norm_num
  nlinarith
theorem flat_comparator_no_crossover {x:ℝ}(xp:0<x):1<entropyRatio x:=by
  have h:=mul_le_mul_of_nonneg_left (flatComparisonPower_min (sq_pos_of_pos xp)) (sq_nonneg ratioPowerConst)
  rw [←formal_flat_ratio_power14 xp] at h
  have e:(1:ℝ)^14<entropyRatio x^14:=by rw [one_pow];exact formal_flat_min_bound.trans_le h
  exact (pow_lt_pow_iff_left₀ zero_le_one (ratio_pos xp).le (by decide:14≠0)).mp e
#print axioms flat_comparator_no_crossover
end AdS5CFT4.Moduli.Localized
