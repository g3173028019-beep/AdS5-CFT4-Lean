import AdS5CFT4.SUSY.CollinearCauchyGaussRead
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual Cauchy/Legendre representation of integer collinear seeds.
For z∈(0,1), z∫_0^1 P_n(1−2t)/(1−zt)dt =
(-1)^n (n!)²/(2n+1)! k_{2n+2}(z). The geometric expansion is integrated
with absolute summability, and its first n coefficients vanish by the
verified polynomial Rodrigues identity. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Set Filter MeasureTheory Polynomial RChannel MarginalSpin PositiveLightcone
open scoped Topology Classical Interval

abbrev unitMeasure:Measure ℝ:=volume.restrict (Ioo (0:ℝ) 1)
def cauchyKernel(z t:ℝ):ℝ:=z/(1-z*t)
def cauchyWave(n:ℕ)(z:ℝ):ℝ:=∫t,(realLeg n).eval t*cauchyKernel z t ∂unitMeasure
def cauchyCell(n m:ℕ)(z t:ℝ):ℝ:=z^(m+1)*((realLeg n).eval t*t^m)

lemma actual_legendre_monomial_measure(n m:ℕ):
    (∫t,(realLeg n).eval t*t^m ∂unitMeasure)=∫t in (0:ℝ)..1,(realLeg n).eval t*t^m:=by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

lemma actual_cauchyCell_integrable(n m:ℕ)(z:ℝ):Integrable (cauchyCell n m z) unitMeasure:=by
  have H:Continuous (cauchyCell n m z):=by unfold cauchyCell;have E:Continuous (fun t:ℝ=>(realLeg n).eval t):=(realLeg n).continuous;fun_prop
  exact H.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma actual_cauchyCell_bound(n m:ℕ)(z:ℝ)(Z:z∈UnitOpen):
    (∫t,‖cauchyCell n m z t‖ ∂unitMeasure)≤z^(m+1)*(∫t,‖(realLeg n).eval t‖ ∂unitMeasure):=by
  rw [←integral_const_mul]
  have J:Continuous (fun t:ℝ=>‖(realLeg n).eval t‖):=(realLeg n).continuous.norm
  apply integral_mono_ae (actual_cauchyCell_integrable n m z).norm ((J.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  unfold cauchyCell
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (pow_nonneg Z.1.le _),Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)) (pow_nonneg Z.1.le _)

lemma actual_cauchyCell_sum(n:ℕ)(z:ℝ)(Z:z∈UnitOpen):
    HasSum (fun m=>∫t,cauchyCell n m z t ∂unitMeasure) (cauchyWave n z):=by
  have S:Summable (fun m:ℕ=>z^(m+1)*(∫t,‖(realLeg n).eval t‖ ∂unitMeasure)):=by
    have P:‖z‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos Z.1] using Z.2
    simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using ((summable_geometric_of_norm_lt_one P).mul_left z).mul_right (∫t,‖(realLeg n).eval t‖ ∂unitMeasure)
  have F:Summable (fun m=>∫t,‖cauchyCell n m z t‖ ∂unitMeasure):=
    S.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) (fun m=>actual_cauchyCell_bound n m z Z)
  have E:=hasSum_integral_of_summable_integral_norm (fun m=>actual_cauchyCell_integrable n m z) F
  unfold cauchyWave
  have A:∀ᵐ t ∂unitMeasure,∑'m,cauchyCell n m z t=(realLeg n).eval t*cauchyKernel z t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have P:‖z*t‖<1:=by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg Z.1.le ht.1.le)]
      exact (mul_le_of_le_one_right Z.1.le ht.2.le).trans_lt Z.2
    have H:= (hasSum_geometric_of_norm_lt_one P).mul_left ((realLeg n).eval t*z)
    have J:HasSum (fun m=>cauchyCell n m z t) ((realLeg n).eval t*cauchyKernel z t):=by
      convert H using 1
      · funext m;unfold cauchyCell;rw [pow_succ,mul_pow];ring
      · unfold cauchyKernel;ring
    exact J.tsum_eq
  rw [integral_congr_ae A] at E
  exact E

theorem actual_collinear_cauchy_seed(n:ℕ)(z:ℝ)(Z:z∈UnitOpen):
    cauchyWave n z=(-1:ℝ)^n*cauchyMass n*lcRealSeed ((n:ℝ)+1) z:=by
  have J:=actual_cauchyCell_sum n z Z
  have K:(∑m∈Finset.range n,∫t,cauchyCell n m z t ∂unitMeasure)=0:=by
    apply Finset.sum_eq_zero
    intro m hm
    unfold cauchyCell
    rw [integral_const_mul,actual_legendre_monomial_measure,actual_legendre_monomial_below n m (Finset.mem_range.mp hm),mul_zero]
  have H:HasSum (fun k:ℕ=>∫t,cauchyCell n (k+n) z t ∂unitMeasure) (cauchyWave n z):=by
    simpa [K] using (hasSum_nat_add_iff' n).mpr J
  have G:=((actual_mixedGauss_real_summable (h:=(n:ℝ)+1) (by positivity) 0 Z.1.le Z.2).hasSum).mul_left
    ((-1:ℝ)^n*cauchyMass n*z^(n+1))
  have T:HasSum (fun k:ℕ=>∫t,cauchyCell n (k+n) z t ∂unitMeasure)
    ((-1:ℝ)^n*cauchyMass n*lcRealSeed ((n:ℝ)+1) z):=by
    unfold lcRealSeed gaussRealSeries
    rw [←Nat.cast_succ,Real.rpow_natCast]
    convert G using 1
    · funext k
      unfold cauchyCell
      rw [integral_const_mul,actual_legendre_monomial_measure,show k+n=n+k by omega,
         actual_legendre_monomial_gauss,show n+k+1=n+1+k by omega,pow_add]
      ring
    · simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one];ring
  exact H.unique T

#print axioms actual_cauchyCell_sum
#print axioms actual_collinear_cauchy_seed
end AdS5CFT4.SUSY.CollinearCauchy
