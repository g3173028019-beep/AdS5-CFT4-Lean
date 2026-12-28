import AdS5CFT4.SUSY.DOParameterBounds
import AdS5CFT4.SUSY.DOParameterBlock
/-! Explicit true norm bounds for a fixed separated ordinary
DO block and its exchanged-dimension derivative over a compact
long-weight interval. The lower half-weight lies in [b,b+1],
so the higher one lies in [b+ℓ+1,b+ℓ+2]. The constants are
the actual positive convergent Gauss series. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Blocks

def DOBlockBound(b s:ℝ)(l:ℕ)(z y:ℂ):ℝ:=
  ‖pref z y‖*(seedBound (b+l+1) s z*seedBound b s y+
    seedBound b s z*seedBound (b+l+1) s y)

def DOBlockSlopeBound(b s:ℝ)(l:ℕ)(z y:ℂ):ℝ:=
  ‖pref z y‖*(1/2*seedSlopeBound (b+l+1) s z*seedBound b s y+
    seedBound (b+l+1) s z*(1/2*seedSlopeBound b s y)+
    1/2*seedSlopeBound b s z*seedBound (b+l+1) s y+
    seedBound b s z*(1/2*seedSlopeBound (b+l+1) s y))

lemma low_high_real_shift(Δ:ℝ)(l:ℕ):highReal Δ l=lowReal Δ l+l+1:=by
  unfold highReal lowReal
  ring

lemma actual_DO_seed_high_bound(b Δ s:ℝ)(l:ℕ)(hb:0<b)(hs:0≤s)
    (H0:b≤lowReal Δ l)(H1:lowReal Δ l≤b+1){z:ℂ}(Z:‖z‖<1):
    ‖seed s s (high (Δ:ℂ) l) z‖≤seedBound (b+l+1) s z:=by
  rw [←highReal_cast]
  apply actual_seed_uniform_bound _ _ _ (by positivity) hs _ _ Z
  · rw [low_high_real_shift];linarith
  · rw [low_high_real_shift];linarith

lemma actual_DO_seed_low_bound(b Δ s:ℝ)(l:ℕ)(hb:0<b)(hs:0≤s)
    (H0:b≤lowReal Δ l)(H1:lowReal Δ l≤b+1){z:ℂ}(Z:‖z‖<1):
    ‖seed s s (low (Δ:ℂ) l) z‖≤seedBound b s z:=by
  rw [←lowReal_cast]
  exact actual_seed_uniform_bound b _ s hb hs H0 H1 Z

lemma actual_DO_seed_high_slope_bound(b Δ s:ℝ)(l:ℕ)(hb:0<b)(hs:0≤s)
    (H0:b≤lowReal Δ l)(H1:lowReal Δ l≤b+1){z:ℂ}(Z:‖z‖<1):
    ‖highSeedSlope Δ s l z‖≤1/2*seedSlopeBound (b+l+1) s z:=by
  unfold highSeedSlope
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num :0≤(1/2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply actual_seed_slope_uniform_bound _ _ _ (by positivity) hs _ _ Z
  · rw [low_high_real_shift];linarith
  · rw [low_high_real_shift];linarith

lemma actual_DO_seed_low_slope_bound(b Δ s:ℝ)(l:ℕ)(hb:0<b)(hs:0≤s)
    (H0:b≤lowReal Δ l)(H1:lowReal Δ l≤b+1){z:ℂ}(Z:‖z‖<1):
    ‖lowSeedSlope Δ s l z‖≤1/2*seedSlopeBound b s z:=by
  unfold lowSeedSlope
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num :0≤(1/2:ℝ))]
  exact mul_le_mul_of_nonneg_left (actual_seed_slope_uniform_bound b _ s hb hs H0 H1 Z) (by norm_num)

theorem actual_DO_block_uniform_bound(b Δ s:ℝ)(l:ℕ)(hb:0<b)(hs:0≤s)
    (H0:b≤lowReal Δ l)(H1:lowReal Δ l≤b+1){z y:ℂ}(Z:‖z‖<1)(Y:‖y‖<1):
    ‖dolanOsborn s s (Δ:ℂ) l z y‖≤DOBlockBound b s l z y:=by
  have A:=actual_DO_seed_high_bound b Δ s l hb hs H0 H1 Z
  have B:=actual_DO_seed_low_bound b Δ s l hb hs H0 H1 Y
  have C:=actual_DO_seed_low_bound b Δ s l hb hs H0 H1 Z
  have D:=actual_DO_seed_high_bound b Δ s l hb hs H0 H1 Y
  unfold dolanOsborn block alternating DOBlockBound
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul A B (norm_nonneg _) ((norm_nonneg _).trans A))
    (mul_le_mul C D (norm_nonneg _) ((norm_nonneg _).trans C))

theorem actual_DO_block_slope_uniform_bound(b Δ s:ℝ)(l:ℕ)(hb:0<b)(hs:0≤s)
    (H0:b≤lowReal Δ l)(H1:lowReal Δ l≤b+1){z y:ℂ}(Z:‖z‖<1)(Y:‖y‖<1):
    ‖DOParameterDerivative Δ s l z y‖≤DOBlockSlopeBound b s l z y:=by
  have A:=actual_DO_seed_high_bound b Δ s l hb hs H0 H1 Z
  have B:=actual_DO_seed_low_bound b Δ s l hb hs H0 H1 Y
  have C:=actual_DO_seed_low_bound b Δ s l hb hs H0 H1 Z
  have D:=actual_DO_seed_high_bound b Δ s l hb hs H0 H1 Y
  have Az:=actual_DO_seed_high_slope_bound b Δ s l hb hs H0 H1 Z
  have By:=actual_DO_seed_low_slope_bound b Δ s l hb hs H0 H1 Y
  have Cz:=actual_DO_seed_low_slope_bound b Δ s l hb hs H0 H1 Z
  have Dy:=actual_DO_seed_high_slope_bound b Δ s l hb hs H0 H1 Y
  let p:=highSeedSlope Δ s l z*seed s s (low (Δ:ℂ) l) y
  let q:=seed s s (high (Δ:ℂ) l) z*lowSeedSlope Δ s l y
  let r:=lowSeedSlope Δ s l z*seed s s (high (Δ:ℂ) l) y
  let u:=seed s s (low (Δ:ℂ) l) z*highSeedSlope Δ s l y
  have P:‖p‖≤1/2*seedSlopeBound (b+l+1) s z*seedBound b s y:=by
    unfold p;rw [norm_mul]
    exact mul_le_mul Az B (norm_nonneg _) ((norm_nonneg _).trans Az)
  have Q:‖q‖≤seedBound (b+l+1) s z*(1/2*seedSlopeBound b s y):=by
    unfold q;rw [norm_mul]
    exact mul_le_mul A By (norm_nonneg _) ((norm_nonneg _).trans A)
  have R:‖r‖≤1/2*seedSlopeBound b s z*seedBound (b+l+1) s y:=by
    unfold r;rw [norm_mul]
    exact mul_le_mul Cz D (norm_nonneg _) ((norm_nonneg _).trans Cz)
  have U:‖u‖≤seedBound b s z*(1/2*seedSlopeBound (b+l+1) s y):=by
    unfold u;rw [norm_mul]
    exact mul_le_mul C Dy (norm_nonneg _) ((norm_nonneg _).trans C)
  unfold DOParameterDerivative DOBlockSlopeBound
  change ‖pref z y*(p+q-r-u)‖≤_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith [norm_sub_le (p+q-r) u,norm_sub_le (p+q) r,norm_add_le p q]

#print axioms actual_DO_block_uniform_bound
#print axioms actual_DO_block_slope_uniform_bound
end AdS5CFT4.SUSY.MarginalSpin
