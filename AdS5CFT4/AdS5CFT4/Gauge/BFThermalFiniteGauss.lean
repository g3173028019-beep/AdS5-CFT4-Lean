import AdS5CFT4.Gauge.BFThermalFiniteEdge
import AdS5CFT4.Moduli.BFScreenHorizonUV
/-! Match the independently defined thermal Euler-integral and Gauss
series by the actual conserved Wronskian and regular horizon value.
The complete finite coefficient is therefore not an assumed connection
formula, and applies to the independently measured BF mixed ratio. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Moduli.BFScreen
def wronskian(t:ℝ):ℝ:=t*(1-t)*(gauss (1/2) t*h1 t-h0 t*gaussPrime (1/2) t)
theorem gauss_series_positive {t:ℝ}(ht:0≤t)(h1t:t<1):0<h0 t:=by
  have S:=half_real_series ht h1t
  rw [←S.tsum_eq]
  exact S.summable.tsum_pos (fun i=>mul_nonneg (pow_nonneg ht _) (hc_pos i).le) 0 (by simpa using hc_pos 0)
theorem wronskian_jet {t:ℝ}(ht:0≤t)(h1t:t<1):HasDerivAt wronskian 0 t:=by
  have H:=half_jets (show |t|<1 by simpa [abs_of_nonneg ht] using h1t)
  have E:=half_ODE (show |t|<1 by simpa [abs_of_nonneg ht] using h1t)
  have J:=gauss_jet (by norm_num:0<(1/2:ℝ)) (by norm_num) h1t
  have K:=gauss_prime_jet (by norm_num:0<(1/2:ℝ)) (by norm_num) h1t
  have T:=actual_gauss_ode (by norm_num:0<(1/2:ℝ)) (by norm_num) h1t
  unfold eulerOp at T
  norm_num at T
  unfold wronskian
  apply (((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).mul
    ((J.mul H.2).sub (H.1.mul K))).congr_deriv
  norm_num
  linear_combination gauss (1/2) t*E-h0 t*T
theorem wronskian_zero {t:ℝ}(ht:0≤t)(h1t:t<1):wronskian t=0:=by
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (f:=wronskian) (f':=fun _=>0)
    (fun x hx=>wronskian_jet (by rw [uIcc_of_le ht] at hx;exact hx.1)
      (by rw [uIcc_of_le ht] at hx;exact hx.2.trans_lt h1t)) intervalIntegrable_const
  have E:wronskian t-wronskian 0=0:=by simpa using I.symm
  simpa [wronskian] using E
theorem gauss_ratio_jet {t:ℝ}(ht:0<t)(h1t:t<1):
    HasDerivAt (fun x=>gauss (1/2) x/h0 x) 0 t:=by
  have H:gauss (1/2) t*h1 t-h0 t*gaussPrime (1/2) t=0:=by
    exact (mul_eq_zero.mp (wronskian_zero ht.le h1t)).resolve_left (by positivity [sub_pos.mpr h1t] : t*(1-t)≠0)
  have D:=gauss_jet (by norm_num:0<(1/2:ℝ)) (by norm_num) h1t
  apply (D.div (half_jets (by simpa [abs_of_pos ht] using h1t)).1 (gauss_series_positive ht.le h1t).ne').congr_deriv
  rw [show gaussPrime (1/2) t*h0 t-gauss (1/2) t*h1 t=0 by linear_combination -H,zero_div]
theorem actual_gauss_equality {t:ℝ}(ht:0≤t)(h1t:t<1):gauss (1/2) t=h0 t:=by
  have C:ContinuousOn (fun x=>gauss (1/2) x/h0 x) (Icc 0 t):=by
    intro x hx
    have D:=gauss_jet (by norm_num:0<(1/2:ℝ)) (by norm_num) (hx.2.trans_lt h1t)
    have H:=half_jets (show |x|<1 by rw [abs_of_nonneg hx.1];exact hx.2.trans_lt h1t)
    exact (D.div H.1 (gauss_series_positive hx.1 (hx.2.trans_lt h1t)).ne').continuousAt.continuousWithinAt
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht C
    (fun x hx=>gauss_ratio_jet hx.1 (hx.2.trans h1t)) (intervalIntegrable_const (μ:=volume))
  have E:gauss (1/2) t/h0 t-gauss (1/2) 0/h0 0=0:=by simpa using I.symm
  have O:h0 0=1:=by simpa [horizonY] using horizon_amplitude
  rw [true_regular_H (by norm_num:0<(1/2:ℝ)) (by norm_num),O,div_one,sub_eq_zero] at E
  exact (div_eq_one_iff_eq (gauss_series_positive ht h1t).ne').mp E
#print axioms actual_gauss_equality
end AdS5CFT4.Gauge.MassThermal
