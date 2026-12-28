import AdS5CFT4.SUSY.LightconeGaussMonotoneCoeff
/-! The ratio of two actual zero-balanced Gauss series is monotone in z.
The coefficient proof is a finite symmetrized determinant sum followed by
genuine convergent positive series limits, not an asymptotic in spin. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter Set PositiveLightcone
open scoped Topology

lemma actual_power_cross_le(x y:ℝ)(X:0≤x)(XY:x≤y){m n:ℕ}(MN:m≤n):
    y^m*x^n≤y^n*x^m:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le MN
  rw [pow_add,pow_add]
  have A:=pow_le_pow_left₀ X XY k
  have B:=mul_le_mul_of_nonneg_left A (mul_nonneg (pow_nonneg (X.trans XY) m) (pow_nonneg X m))
  nlinarith only [B]

def partialGauss(h z:ℝ)(k:ℕ):ℝ:=∑n∈Finset.range k,coeff h 0 n*z^n

lemma actual_partial_gauss_ratio(h g x y:ℝ)(H:0<h)(G:h≤g)(X:0≤x)(XY:x≤y)(k:ℕ):
    partialGauss g x k*partialGauss h y k≤partialGauss g y k*partialGauss h x k:=by
  let A(m n:ℕ):ℝ:=coeff g 0 m*y^m*(coeff h 0 n*x^n)-
      coeff g 0 m*x^m*(coeff h 0 n*y^n)
  have P(m n:ℕ):0≤A m n+A n m:=by
    have E:A m n+A n m=(coeff g 0 m*coeff h 0 n-coeff g 0 n*coeff h 0 m)*
        (y^m*x^n-y^n*x^m):=by dsimp [A];ring
    rw [E]
    rcases le_total m n with MN|NM
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (actual_coeff_cross_le h g H G MN))
        (sub_nonpos.mpr (actual_power_cross_le x y X XY MN))
    · exact mul_nonneg (sub_nonneg.mpr (actual_coeff_cross_le h g H G NM))
        (sub_nonneg.mpr (actual_power_cross_le x y X XY NM))
  have Q:0≤∑m∈Finset.range k,∑n∈Finset.range k,(A m n+A n m):=
    Finset.sum_nonneg fun m _=>Finset.sum_nonneg fun n _=>P m n
  have C:(∑m∈Finset.range k,∑n∈Finset.range k,A n m)=∑m∈Finset.range k,∑n∈Finset.range k,A m n:=
    Finset.sum_comm
  simp_rw [Finset.sum_add_distrib] at Q
  rw [C] at Q
  have D:0≤∑m∈Finset.range k,∑n∈Finset.range k,A m n:=by linarith
  have E:(∑m∈Finset.range k,∑n∈Finset.range k,A m n)=
      partialGauss g y k*partialGauss h x k-partialGauss g x k*partialGauss h y k:=by
    simp_rw [A,Finset.sum_sub_distrib,←Finset.mul_sum]
    unfold partialGauss
    rw [←Finset.sum_mul,←Finset.sum_mul]
  rw [E] at D
  exact sub_nonneg.mp D

lemma actual_partial_gauss_limit(h z:ℝ)(H:0<h)(Z:z∈UnitOpen):
    Tendsto (partialGauss h z) atTop (𝓝 (gaussRealSeries h 0 z)):=
  (actual_mixedGauss_real_summable H 0 Z.1.le Z.2).hasSum.tendsto_sum_nat

theorem actual_gauss_series_ratio(h g x y:ℝ)(H:0<h)(G:h≤g)(X:x∈UnitOpen)(Y:y∈UnitOpen)(XY:x≤y):
    gaussRealSeries g 0 x*gaussRealSeries h 0 y≤gaussRealSeries g 0 y*gaussRealSeries h 0 x:=
  le_of_tendsto_of_tendsto ((actual_partial_gauss_limit g x (H.trans_le G) X).mul (actual_partial_gauss_limit h y H Y))
    ((actual_partial_gauss_limit g y (H.trans_le G) Y).mul (actual_partial_gauss_limit h x H X))
    (Eventually.of_forall (actual_partial_gauss_ratio h g x y H G X.1.le XY))

lemma actual_gauss_series_ge_one(h z:ℝ)(H:0<h)(Z:z∈UnitOpen):1≤gaussRealSeries h 0 z:=by
  have A:∀n,0≤coeff h 0 n*z^n:=fun n=>mul_nonneg (coeff_nonneg H 0 n) (pow_nonneg Z.1.le _)
  have E:= (actual_mixedGauss_real_summable H 0 Z.1.le Z.2).le_tsum 0 (fun n _=>A n)
  simpa [gaussRealSeries,coeff_zero] using E

lemma actual_gauss_series_weight_mono(h g z:ℝ)(H:0<h)(G:h≤g)(Z:z∈UnitOpen):
    gaussRealSeries h 0 z≤gaussRealSeries g 0 z:=
  (actual_mixedGauss_real_summable H 0 Z.1.le Z.2).tsum_le_tsum
    (fun n=>mul_le_mul_of_nonneg_right (actual_gauss_coeff_weight_mono h g H G n) (pow_nonneg Z.1.le _))
    (actual_mixedGauss_real_summable (H.trans_le G) 0 Z.1.le Z.2)

#print axioms actual_partial_gauss_ratio
#print axioms actual_gauss_series_ratio
end AdS5CFT4.SUSY.MarginalSpin
