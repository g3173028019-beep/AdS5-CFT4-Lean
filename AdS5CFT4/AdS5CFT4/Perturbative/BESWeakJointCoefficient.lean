import AdS5CFT4.Perturbative.BESAllBessel

/-! A true local coupling-Lipschitz bound for every physical BES coefficient,
derived from the defining angular Bessel period and Bose integral. In
particular its Lipschitz coefficient tends to zero with both couplings. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set

theorem allJ_difference (n:ℕ) (x y:ℝ):|allJ n x-allJ n y| ≤ 2* |x-y|:=by
  let a:ℝ:=((-1:ℝ)^(n/2))/π
  have E:allJ n x-allJ n y=a*(∫θ in (0:ℝ)..π,
      cos ((n:ℝ)*θ)*(evenWave n x θ-evenWave n y θ)):=by
    unfold allJ
    rw [←mul_sub]
    congr 1
    have A:Continuous (fun θ=>cos ((n:ℝ)*θ)*evenWave n x θ):=
      (by fun_prop:Continuous (fun θ:ℝ=>cos ((n:ℝ)*θ))).mul (evenWave_cont n x)
    have B:Continuous (fun θ=>cos ((n:ℝ)*θ)*evenWave n y θ):=
      (by fun_prop:Continuous (fun θ:ℝ=>cos ((n:ℝ)*θ))).mul (evenWave_cont n y)
    rw [←intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _)]
    congr 1
    funext θ;ring
  rw [E,abs_mul]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=π) (C:=2* |x-y|)
    (f:=fun θ=>cos ((n:ℝ)*θ)*(evenWave n x θ-evenWave n y θ)) (fun θ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      have C:|2*x*cos θ-2*y*cos θ|≤2* |x-y|:=by
        rw [show 2*x*cos θ-2*y*cos θ=2*(x-y)*cos θ by ring,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
      have D:|evenWave n x θ-evenWave n y θ|≤2* |x-y|:=by
        unfold evenWave
        split
        · exact (abs_cos_sub_cos_le _ _).trans C
        · exact (abs_sin_sub_sin_le _ _).trans C
      exact (mul_le_mul (abs_cos_le_one _) D (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have A:|a|=1/π:=by simp [a,abs_div,abs_pow,abs_of_pos pi_pos]
  rw [Real.norm_eq_abs] at H
  rw [A]
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by rw [sub_zero,abs_of_pos pi_pos];field_simp)

theorem allKernel_difference (g h:ℝ) (n m:ℕ) {t:ℝ}(T:0<t):
    |allKernel g n m t-allKernel h n m t| ≤
      4*(|g|+|h|)* |g-h| *boseMoment 1 t:=by
  let a:=allJ (n+1) (g*t)
  let b:=allJ (m+1) (g*t)
  let c:=allJ (n+1) (h*t)
  let d:=allJ (m+1) (h*t)
  have D:0<t*(exp t-1):=mul_pos T (sub_pos.mpr (one_lt_exp_iff.mpr T))
  change |a*b/(t*(exp t-1))-c*d/(t*(exp t-1))|≤_
  rw [←sub_div,abs_div,abs_of_pos D,show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  have U:|a-c|≤2* |g-h| *t:=by
    have V:=allJ_difference (n+1) (g*t) (h*t)
    rwa [←sub_mul,abs_mul,abs_of_pos T,←mul_assoc] at V
  have V:|b-d|≤2* |g-h| *t:=by
    have W:=allJ_difference (m+1) (g*t) (h*t)
    rwa [←sub_mul,abs_mul,abs_of_pos T,←mul_assoc] at W
  have B:|b|≤2* |g| *t:=by
    have H:=allJ_small (m+1) (by omega) (g*t)
    rwa [abs_mul,abs_of_pos T,←mul_assoc] at H
  have C:|c|≤2* |h| *t:=by
    have H:=allJ_small (n+1) (by omega) (h*t)
    rwa [abs_mul,abs_of_pos T,←mul_assoc] at H
  have H:|((a-c)*b+c*(b-d))|≤(2* |g-h| *t)*(2* |g| *t)+(2* |h| *t)*(2* |g-h| *t):=by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul U B (abs_nonneg _) (by positivity))
      (mul_le_mul C V (abs_nonneg _) (by positivity))
  refine (div_le_div_of_nonneg_right H D.le).trans_eq ?_
  unfold boseMoment
  rw [pow_one]
  field_simp [T.ne',(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne']
  <;> ring

theorem allCoefficient_difference (g h:ℝ)(n m:ℕ):
    |allCoefficient g n m-allCoefficient h n m|≤
      8*(|g|+|h|)* |g-h| *((n:ℝ)+1)*((m:ℝ)+1)*zeta 2:=by
  have E:∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),‖allKernel g n m t-allKernel h n m t‖≤4*(|g|+|h|)* |g-h| *boseMoment 1 t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    rw [Real.norm_eq_abs]
    exact allKernel_difference g h n m T
  have F:=norm_integral_le_of_norm_le ((bose_L1 1 (by decide)).const_mul (4*(|g|+|h|)* |g-h|)) E
  rw [Real.norm_eq_abs,integral_const_mul,bose_eval 1 (by decide)] at F
  unfold allCoefficient
  rw [←mul_sub,←integral_sub (allKernel_L1 g n m) (allKernel_L1 h n m),abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0≤2*((n:ℝ)+1)*((m:ℝ)+1))]
  calc
    _≤(2*((n:ℝ)+1)*((m:ℝ)+1)*1)*(4*(|g|+|h|)* |g-h| *((Nat.factorial 1:ℝ)*zeta 2)):=mul_le_mul
      (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)) F (abs_nonneg _) (by positivity)
    _=_:=by norm_num;ring

#print axioms allCoefficient_difference
end AdS5CFT4.Perturbative.BES
