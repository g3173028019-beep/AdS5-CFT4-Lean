import AdS5CFT4.SUSY.CrossedDONormalDomain
/-! Actual modulus majorants on the entire open crossing chart.
Positive Pochhammer coefficients bound the complex Gauss series by
its positive real series at a larger radius. The logarithm lift has
the literal correct real part, so its possibly nontrivial imaginary
sheet never spoils these real-weight modulus bounds. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter MarginalSpin PositiveLightcone Blocks LocalCircleLog
open scoped Topology

lemma actual_gauss_modulus_bound(h b:ℝ)(H:0<h)(B:b∈UnitOpen)(z:ℂ)(Z:‖z‖≤b):
    ‖(gauss (h:ℂ) h (2*h)).sum z‖≤gaussRealSeries h 0 b:=by
  have R:‖z‖<1:=Z.trans_lt B.2
  have J:=actual_mixedGauss_sum H 0 R
  simp only [add_zero] at J
  have SI:Summable (fun n:ℕ=>‖(coeff h 0 n:ℂ)*z^n‖):=by
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg H 0 _),norm_pow] using
      actual_mixedGauss_real_summable H 0 (norm_nonneg z) R
  have S:=actual_mixedGauss_real_summable H 0 B.1.le B.2
  rw [←J.tsum_eq]
  calc
    _≤∑'n:ℕ,‖(coeff h 0 n:ℂ)*z^n‖:=norm_tsum_le_tsum_norm SI
    _≤gaussRealSeries h 0 b:=by
      unfold gaussRealSeries
      apply SI.tsum_le_tsum _ S
      intro n
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_nonneg H 0 _),norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) Z _) (coeff_nonneg H 0 _)

lemma actual_seed_chart_modulus_bound(h r t b:ℝ)(H:0<h)(P:0<r)(B:b∈UnitOpen)(z:ℂ)
    (Z:‖1-z‖≤b)(N:1-z≠0):‖seedChart h r t z‖≤lcRealSeed h b:=by
  have W:0<‖1-z‖:=norm_pos_iff.mpr N
  unfold seedChart lcRealSeed
  rw [norm_mul,Complex.norm_exp,show ((h:ℂ)*localLog r t z).re=h*Real.log ‖1-z‖ by
      simp [Complex.mul_re,actual_chart_log_real r t P z N],mul_comm h,←rpow_def_of_pos W]
  exact mul_le_mul (rpow_le_rpow W.le Z H.le) (actual_gauss_modulus_bound h b H B (1-z) Z)
    (norm_nonneg _) (rpow_nonneg B.1.le _)

lemma actual_pref_modulus_bound(a b:ℝ)(B:0<b)(A:b<a)(z:ℂ)(Z:‖1-z‖≤b):
    ‖pref (a:ℂ) (1-z)‖≤a*b/(a-b):=by
  have P:0<a:=B.trans A
  have D:0<a-b:=sub_pos.mpr A
  have H:=norm_sub_norm_le (a:ℂ) (1-z)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos P] at H
  have E:a-b≤‖(a:ℂ)-(1-z)‖:=by linarith
  unfold pref
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P]
  calc
    _≤a*b/‖(a:ℂ)-(1-z)‖:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Z P.le) (norm_nonneg _)
    _≤_:=div_le_div_of_nonneg_left (mul_nonneg P.le B.le) D E

lemma actual_power_chart_modulus_bound(δ r t m b:ℝ)(D:0≤δ)(P:0<r)(M:0<m)(B:b<1)(z:ℂ)
    (Z:z∈chartRegion r t m b):‖LorentzInversion.powerChart δ r t z‖≤((1+b)/m)^δ:=by
  have W:0<‖1-z‖:=M.trans Z.1
  have N:1-z≠0:=norm_pos_iff.mp W
  have Y:0<‖z‖:=(actual_chart_z_re z b Z.2.1 B).trans_le (Complex.re_le_norm _)
  have E:‖z‖≤1+b:=by
    have H:=norm_sub_le (1:ℂ) (1-z)
    rw [sub_sub_cancel,norm_one] at H
    linarith [Z.2.1]
  unfold LorentzInversion.powerChart
  rw [Complex.norm_exp,show ((δ:ℂ)*(Complex.log z-localLog r t z)).re=
      δ*Real.log (‖z‖/‖1-z‖) by
      simp [Complex.mul_re,Complex.sub_re,Complex.log_re,actual_chart_log_real r t P z N,Real.log_div Y.ne' W.ne']]
  rw [mul_comm δ,←rpow_def_of_pos (div_pos Y W)]
  apply rpow_le_rpow (div_nonneg Y.le W.le) _ D
  calc
    _≤(1+b)/‖1-z‖:=div_le_div_of_nonneg_right E W.le
    _≤_:=div_le_div_of_nonneg_left (Y.le.trans E) M Z.1.le

#print axioms actual_gauss_modulus_bound
#print axioms actual_seed_chart_modulus_bound
#print axioms actual_pref_modulus_bound
#print axioms actual_power_chart_modulus_bound
end AdS5CFT4.SUSY.CrossedDO
