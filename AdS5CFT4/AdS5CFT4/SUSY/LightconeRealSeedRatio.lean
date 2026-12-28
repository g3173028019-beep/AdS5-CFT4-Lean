import AdS5CFT4.SUSY.LightconeGaussMonotoneRatio
import AdS5CFT4.SUSY.LightconeDOEdge
/-! Reassemble the actual Pochhammer-series chart into the separated
Dolan--Osborn wave and prove its uniform spin-sensitive determinant
estimate. Historical PositivePartialWaves has an independent recursive
coefficient proof; its cold closure exceeds the bounded recovery cap.
Here the freshly verified Pochhammer chart is used directly. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Set Filter Blocks PositiveLightcone
open scoped Topology

def lcRealSeed(h z:ℝ):ℝ:=z^h*gaussRealSeries h 0 z

theorem actual_lc_seed(h z:ℝ)(H:0<h)(Z:z∈UnitOpen):
    (lcRealSeed h z:ℂ)=seed 0 0 (h:ℂ) (z:ℂ):=by
  unfold lcRealSeed seed
  simp only [add_zero,Complex.ofReal_mul,Complex.ofReal_cpow Z.1.le]
  congr 1
  unfold gaussRealSeries
  rw [Complex.ofReal_tsum]
  simp_rw [Complex.ofReal_mul,Complex.ofReal_pow]
  have V:‖(z:ℂ)‖<1:=by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Z.1] using Z.2
  simpa only [add_zero] using (actual_mixedGauss_sum H 0 V).tsum_eq

lemma actual_lc_seed_floor(h z:ℝ)(H:0<h)(Z:z∈UnitOpen):z^h≤lcRealSeed h z:=by
  unfold lcRealSeed
  exact le_mul_of_one_le_right (rpow_nonneg Z.1.le h) (actual_gauss_series_ge_one h z H Z)

lemma actual_lc_seed_pos(h z:ℝ)(H:0<h)(Z:z∈UnitOpen):0<lcRealSeed h z:=
  (rpow_pos_of_pos Z.1 h).trans_le (actual_lc_seed_floor h z H Z)

lemma actual_half_seed_upper(h:ℝ)(H:0<h)(B:h≤3):
    lcRealSeed h (1/2)≤gaussRealSeries 3 0 (1/2):=by
  have Z:(1/2:ℝ)∈UnitOpen:=by constructor <;>norm_num
  unfold lcRealSeed
  have A:0≤gaussRealSeries h 0 (1/2):=zero_le_one.trans (actual_gauss_series_ge_one h _ H Z)
  have C: (1/2:ℝ)^h≤1:=rpow_le_one Z.1.le Z.2.le H.le
  exact (mul_le_of_le_one_left A C).trans (actual_gauss_series_weight_mono h 3 _ H B Z)

theorem actual_seed_spin_ratio(h x y:ℝ)(l:ℕ)(H:0<h)(X:x∈UnitOpen)(Y:y∈UnitOpen)(XY:x≤y):
    lcRealSeed (h+(l+1:ℕ)) x*lcRealSeed h y≤
      (x/y)^(l+1)*lcRealSeed h x*lcRealSeed (h+(l+1:ℕ)) y:=by
  let g:=h+(l+1:ℕ)
  have G:h≤g:=by dsimp [g];exact le_add_of_nonneg_right (by positivity)
  have M:=actual_gauss_series_ratio h g x y H G X Y XY
  have J:=mul_le_mul_of_nonneg_left M (mul_nonneg (rpow_nonneg X.1.le g) (rpow_nonneg Y.1.le h))
  change lcRealSeed g x*lcRealSeed h y≤_
  unfold lcRealSeed
  calc
    _=x^g*y^h*(gaussRealSeries g 0 x*gaussRealSeries h 0 y):=by ring
    _≤x^g*y^h*(gaussRealSeries g 0 y*gaussRealSeries h 0 x):=J
    _=_:=by
      dsimp only [g]
      rw [rpow_add X.1,rpow_add Y.1,rpow_natCast,rpow_natCast,div_pow]
      field_simp [pow_ne_zero _ Y.1.ne'] <;> ring

def lcRealWave(h g x y:ℝ):ℝ:=x*y/(y-x)*
    (lcRealSeed h x*lcRealSeed g y-lcRealSeed g x*lcRealSeed h y)

theorem actual_lc_wave(h g x y:ℝ)(H:0<h)(G:0<g)(X:x∈UnitOpen)(Y:y∈UnitOpen)(N:x≠y):
    (lcRealWave h g x y:ℂ)=block (seed 0 0 (g:ℂ)) (seed 0 0 (h:ℂ)) (x:ℂ) (y:ℂ):=by
  unfold lcRealWave block alternating pref
  push_cast
  rw [actual_lc_seed h x H X,actual_lc_seed g y G Y,actual_lc_seed g x G X,actual_lc_seed h y H Y]
  have C:(x:ℂ)≠(y:ℂ):=by exact_mod_cast N
  field_simp [sub_ne_zero.mpr C,sub_ne_zero.mpr C.symm]
  ring

#print axioms actual_lc_seed
#print axioms actual_seed_spin_ratio
#print axioms actual_lc_wave
end AdS5CFT4.SUSY.MarginalSpin
