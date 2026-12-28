import AdS5CFT4.SUSY.LightconeRealGaussEdge
/-! For real zero-balanced Gauss seeds, the ratio of literal coefficients
at larger and smaller positive half-weights is monotone in the series
index. This controls the antisymmetric DO block uniformly in spin. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter MarginalDescendant

lemma actual_coeff_pos{h:ℝ}(H:0<h)(n:ℕ):0<coeff h 0 n:=by
  unfold coeff
  rw [add_zero]
  exact div_pos (pow_pos (rise_pos H n) _) (mul_pos (rise_pos (show 0<2*h by positivity) n) (by exact_mod_cast Nat.factorial_pos n))

def seedRatio(h:ℝ)(n:ℕ):ℝ:=(h+n)^2/(((n:ℝ)+1)*(2*h+n))

lemma seedRatio_pos{h:ℝ}(H:0<h)(n:ℕ):0<seedRatio h n:=by
  unfold seedRatio
  positivity

lemma actual_seedRatio_mono(h g:ℝ)(H:0<h)(G:h≤g)(n:ℕ):seedRatio h n≤seedRatio g n:=by
  have G0:0<g:=H.trans_le G
  have N:0≤(n:ℝ):=by positivity
  unfold seedRatio
  apply (div_le_div_iff₀ (by positivity :0<((n:ℝ)+1)*(2*h+n))
    (by positivity :0<((n:ℝ)+1)*(2*g+n))).mpr
  have P:0≤(g-h)*(2*g*h+n*(g+h)):=mul_nonneg (sub_nonneg.mpr G) (by positivity)
  have E:(g+n)^2*(2*h+n)-(h+n)^2*(2*g+n)=(g-h)*(2*g*h+n*(g+h)):=by ring
  rw [←E] at P
  have F:=mul_nonneg P (show 0≤(n:ℝ)+1 by positivity)
  linarith only [show (0:ℝ)≤((g+n)^2*(2*h+n)-(h+n)^2*(2*g+n))*((n:ℝ)+1) by exact F,
    show ((g+n)^2*(2*h+n)-(h+n)^2*(2*g+n))*((n:ℝ)+1)=
      (g+n)^2*((n:ℝ)+1)*(2*h+n)-(h+n)^2*((n:ℝ)+1)*(2*g+n) by ring]

lemma actual_coeff_step_ratio(h:ℝ)(H:0<h)(n:ℕ):coeff h 0 (n+1)=seedRatio h n*coeff h 0 n:=by
  simpa [seedRatio] using coeff_step H 0 n

theorem actual_gauss_coeff_ratio_mono(h g:ℝ)(H:0<h)(G:h≤g):
    Monotone (fun n:ℕ=>coeff g 0 n/coeff h 0 n) :=by
  have G0:0<g:=H.trans_le G
  apply monotone_nat_of_le_succ
  intro n
  rw [actual_coeff_step_ratio h H,actual_coeff_step_ratio g G0]
  apply (div_le_div_iff₀ (actual_coeff_pos H _) (mul_pos (seedRatio_pos H _) (actual_coeff_pos H _))).mpr
  have P:=mul_le_mul_of_nonneg_right (actual_seedRatio_mono h g H G n)
    (mul_nonneg (actual_coeff_pos H n).le (actual_coeff_pos G0 n).le)
  nlinarith only [P]

theorem actual_gauss_coeff_weight_mono(h g:ℝ)(H:0<h)(G:h≤g)(n:ℕ):
    coeff h 0 n≤coeff g 0 n:=by
  have A:=actual_gauss_coeff_ratio_mono h g H G (Nat.zero_le n)
  change coeff g 0 0/coeff h 0 0≤coeff g 0 n/coeff h 0 n at A
  rw [coeff_zero,coeff_zero,div_one] at A
  simpa using (le_div_iff₀ (actual_coeff_pos H n)).mp A

lemma actual_coeff_cross_le(h g:ℝ)(H:0<h)(G:h≤g){m n:ℕ}(MN:m≤n):
    coeff g 0 m*coeff h 0 n≤coeff g 0 n*coeff h 0 m:=
  (div_le_div_iff₀ (actual_coeff_pos H m) (actual_coeff_pos H n)).mp
    (actual_gauss_coeff_ratio_mono h g H G MN)

#print axioms actual_seedRatio_mono
#print axioms actual_gauss_coeff_ratio_mono
end AdS5CFT4.SUSY.MarginalSpin
