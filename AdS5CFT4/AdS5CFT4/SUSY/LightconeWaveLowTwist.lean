import AdS5CFT4.SUSY.LightconeRealSeedRatio
/-! Uniform low-twist comparison of literal ordinary four-dimensional
Dolan--Osborn waves, entirely before the crossed boundary. The spin
increment cancels in the comparison by actual ordered Gauss minors,
so the bound does not deteriorate as arbitrarily large spins enter. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Set Filter PositiveLightcone
open scoped Topology

def halfGauss:ℝ:=gaussRealSeries 3 0 (1/2)
lemma halfGauss_pos:0<halfGauss:=
  zero_lt_one.trans_le (actual_gauss_series_ge_one 3 (1/2) (by norm_num) (by constructor <;> norm_num))

theorem actual_lc_wave_lower(h x y:ℝ)(l:ℕ)(H:0<h)(X:x∈UnitOpen)(Y:y∈UnitOpen)
    (B:x≤1/2)(T:3/4≤y):
    (1/3)*x^(h+1)*lcRealSeed (h+(l+1:ℕ)) y≤lcRealWave h (h+(l+1:ℕ)) x y:=by
  let g:=h+(l+1:ℕ)
  have G:0<g:=by dsimp [g];positivity
  have XY:x<y:=by linarith
  have Q:0≤x/y:=div_nonneg X.1.le Y.1.le
  have N:x/y≤2/3:=(div_le_iff₀ Y.1).mpr (by linarith)
  have M:(x/y)^(l+1)≤(2/3:ℝ):=by
    rw [pow_succ]
    exact (mul_le_of_le_one_left Q (pow_le_one₀ Q (by linarith))).trans N
  have U:=actual_lc_seed_pos h x H X
  have V:=actual_lc_seed_pos g y G Y
  have E:= (actual_seed_spin_ratio h x y l H X Y XY.le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right M U.le) V.le)
  have D:(1/3:ℝ)*lcRealSeed h x*lcRealSeed g y≤
      lcRealSeed h x*lcRealSeed g y-lcRealSeed g x*lcRealSeed h y:=by linarith only [E]
  have S:0≤lcRealSeed h x*lcRealSeed g y-lcRealSeed g x*lcRealSeed h y:=
    (by positivity :0≤(1/3:ℝ)*lcRealSeed h x*lcRealSeed g y).trans D
  have F:x≤x*y/(y-x):=(le_div_iff₀ (sub_pos.mpr XY)).mpr (by nlinarith [sq_nonneg x])
  change (1/3)*x^(h+1)*lcRealSeed g y≤lcRealWave h g x y
  unfold lcRealWave
  rw [rpow_add X.1,rpow_one]
  calc
    _=x*((1/3)*x^h*lcRealSeed g y):=by ring
    _≤x*((1/3)*lcRealSeed h x*lcRealSeed g y):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (actual_lc_seed_floor h x H X) (by norm_num)) V.le) X.1.le
    _≤x*(lcRealSeed h x*lcRealSeed g y-lcRealSeed g x*lcRealSeed h y):=mul_le_mul_of_nonneg_left D X.1.le
    _≤_:=mul_le_mul_of_nonneg_right F S

theorem actual_lc_wave_half_upper(h y:ℝ)(l:ℕ)(H:0<h)(B:h≤3)(Y:y∈UnitOpen)(T:3/4≤y):
    lcRealWave h (h+(l+1:ℕ)) (1/2) y≤(3/2)*halfGauss*lcRealSeed (h+(l+1:ℕ)) y:=by
  let g:=h+(l+1:ℕ)
  have G:0<g:=by dsimp [g];positivity
  have X:(1/2:ℝ)∈UnitOpen:=by constructor <;> norm_num
  have A:=actual_lc_seed_pos h (1/2) H X
  have C:=actual_lc_seed_pos g y G Y
  have D:=actual_lc_seed_pos g (1/2) G X
  have E:=actual_lc_seed_pos h y H Y
  have F:0<y-1/2:=by linarith
  have L:1/2*y/(y-1/2)≤(3/2:ℝ):=(div_le_iff₀ F).mpr (by linarith)
  have N:0≤1/2*y/(y-1/2):=by positivity
  change lcRealWave h g (1/2) y≤_
  unfold lcRealWave
  calc
    _≤(1/2)*y/(y-1/2)*(lcRealSeed h (1/2)*lcRealSeed g y):=
      mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg D.le E.le)) N
    _≤(3/2)*(lcRealSeed h (1/2)*lcRealSeed g y):=mul_le_mul_of_nonneg_right L (mul_nonneg A.le C.le)
    _≤(3/2)*(halfGauss*lcRealSeed g y):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (actual_half_seed_upper h H B) C.le) (by norm_num)
    _=_:=by ring

theorem actual_low_wave_compare(h x y κ:ℝ)(l:ℕ)(H:0<h)(B:h≤3)(K:h+1≤κ)
    (X:x∈UnitOpen)(Y:y∈UnitOpen)(R:x≤1/2)(T:3/4≤y):
    x^κ*lcRealWave h (h+(l+1:ℕ)) (1/2) y≤
      ((9/2)*halfGauss)*lcRealWave h (h+(l+1:ℕ)) x y:=by
  let g:=h+(l+1:ℕ)
  have G:0<g:=by dsimp [g];positivity
  have V:=actual_lc_seed_pos g y G Y
  have M:0≤(3/2)*halfGauss*lcRealSeed g y:=by positivity [halfGauss_pos]
  have P:=actual_lc_wave_lower h x y l H X Y R T
  have E:=actual_lc_wave_half_upper h y l H B Y T
  have F:=mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge X.1 X.2.le K) M
  have J:=mul_le_mul_of_nonneg_left P (show 0≤(9/2:ℝ)*halfGauss by positivity [halfGauss_pos])
  calc
    _≤x^κ*((3/2)*halfGauss*lcRealSeed g y):=mul_le_mul_of_nonneg_left E (rpow_nonneg X.1.le κ)
    _≤x^(h+1)*((3/2)*halfGauss*lcRealSeed g y):=F
    _=((9/2)*halfGauss)*((1/3)*x^(h+1)*lcRealSeed g y):=by ring
    _≤_:=J

#print axioms actual_lc_wave_lower
#print axioms actual_lc_wave_half_upper
#print axioms actual_low_wave_compare
end AdS5CFT4.SUSY.MarginalSpin
