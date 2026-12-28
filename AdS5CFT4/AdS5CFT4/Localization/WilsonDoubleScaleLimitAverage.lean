import AdS5CFT4.Localization.WilsonDoubleScaleAverage
/-! The actual normalized tilted expectation converges in the
critical moving regime for any sequence a_N→∞ and a_N³/N²→γ.
No assumed Gaussian saddle or fixed-genus interchange. -/
open Filter Real
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonDoubleScale
structure Regime(a:ℕ→ℝ)(c:ℝ):Prop where
  high:Tendsto a atTop atTop
  cube:Tendsto (fun n:ℕ↦(a n)^3/(n:ℝ)^2) atTop (𝓝 c)
variable {a:ℕ→ℝ}{c:ℝ}
theorem invRank:Tendsto (fun n:ℕ↦(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
theorem invSqrtRank:Tendsto (fun n:ℕ↦(sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
theorem ratio_zero (H:Regime a c):Tendsto (fun n:ℕ↦a n/n) atTop (𝓝 0):=by
  have T: Tendsto (fun n:ℕ↦sqrt ((a n)^3/(n:ℝ)^2*(a n)⁻¹)) atTop (𝓝 0):=by
    simpa using (H.cube.mul (tendsto_inv_atTop_zero.comp H.high)).sqrt
  refine T.congr' ?_
  filter_upwards [H.high.eventually_gt_atTop (0:ℝ),eventually_ge_atTop 1] with n A N
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  rw [show (a n)^3/(n:ℝ)^2*(a n)⁻¹=(a n/n)^2 by field_simp [A.ne',P.ne'] <;> ring,
    sqrt_sq (div_nonneg A.le P.le)]
theorem square_ratio (H:Regime a c):Tendsto (fun n:ℕ↦(a n)^2/((n:ℝ)*sqrt n)) atTop (𝓝 0):=by
  have T: Tendsto (fun n:ℕ↦sqrt ((a n)^3/(n:ℝ)^2*(a n/n))) atTop (𝓝 0):=by
    simpa using (H.cube.mul (ratio_zero H)).sqrt
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n N
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have Q:=sqrt_pos.mpr P
  rw [show (a n)^3/(n:ℝ)^2*(a n/n)=((a n)^2/(n*sqrt n))^2 by
    rw [div_pow,mul_pow,sq_sqrt P.le];ring,
      sqrt_sq (by positivity)]
theorem radius_ratio (H:Regime a c):Tendsto (fun n:ℕ↦radius n (a n)/n) atTop (𝓝 0):=by
  have T: Tendsto (fun n:ℕ↦a n/n+(sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=by
    simpa using (ratio_zero H).add invSqrtRank
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n N
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have Q:=sqrt_pos.mpr P
  unfold radius
  field_simp [P.ne',Q.ne'];nlinarith [sq_sqrt P.le]
theorem radius_square (H:Regime a c):
    Tendsto (fun n:ℕ↦(radius n (a n))^2/((n:ℝ)*sqrt n)) atTop (𝓝 0):=by
  have T: Tendsto (fun n:ℕ↦(a n)^2/(n*sqrt n)+2*(a n/n)+(sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=by
    simpa using ((square_ratio H).add ((ratio_zero H).const_mul 2)).add invSqrtRank
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n N
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have Q:=sqrt_pos.mpr P
  unfold radius
  field_simp [P.ne',Q.ne']
  nlinarith [sq_sqrt P.le]
theorem error_zero (H:Regime a c):Tendsto (fun n:ℕ↦error n (a n)) atTop (𝓝 0):=by
  let r : ℕ→ℝ := fun n↦radius n (a n)/n
  let s : ℕ→ℝ := fun n↦(radius n (a n))^2/(n*sqrt n)
  have R:Tendsto r atTop (𝓝 0):=radius_ratio H
  have S:Tendsto s atTop (𝓝 0):=radius_square H
  have T:Tendsto (fun n=>r n/2+s n/2+(r n)^2/4+(r n*(n:ℝ)⁻¹)/12+2*(s n)^2+2*(r n)^3) atTop (𝓝 0):=by
    simpa using (((((R.div_const 2).add (S.div_const 2)).add ((R.pow 2).div_const 4)).add
      ((R.mul invRank).div_const 12)).add ((S.pow 2).const_mul 2)).add ((R.pow 3).const_mul 2)
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n N
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have Q:=sqrt_pos.mpr P
  let u:=radius n (a n)
  change u/n/2+(u^2/((n:ℝ)*sqrt n))/2+(u/n)^2/4+
      ((u/n)*(n:ℝ)⁻¹)/12+2*(u^2/((n:ℝ)*sqrt n))^2+2*(u/n)^3=error n (a n)
  have Hs:u^2/((n:ℝ)*sqrt n)/2=sqrt n*u^2/(2*(n:ℝ)^2):=by
    field_simp [P.ne',Q.ne']
    linear_combination -(u^2)*(sq_sqrt P.le)
  have H4:2*(u^2/((n:ℝ)*sqrt n))^2=2*u*(u/n)^3:=by
    rw [div_pow,mul_pow,sq_sqrt P.le];ring
  rw [Hs,H4]
  unfold error
  change _=u/(2*n)+sqrt n*u^2/(2*(n:ℝ)^2)+u^2/(4*(n:ℝ)^2)+u/(12*(n:ℝ)^2)+2*(u+1)*(u/n)^3
  ring
theorem tiltRatio (H:Regime a c):
    Tendsto (fun n:ℕ↦exp (-a n/(2*n))) atTop (𝓝 1):=by
  have T:=((ratio_zero H).neg.div_const 2).rexp
  norm_num at T
  refine T.congr ?_
  intro n;congr 1;ring
theorem tilt_high (H:Regime a c):
    Tendsto (fun n:ℕ↦tilted n (a n)) atTop atTop:=by
  apply tendsto_atTop_mono' atTop _ (H.high.atTop_div_const (by norm_num : 0<(2:ℝ)))
  filter_upwards [(tiltRatio H).eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1)),
    H.high.eventually_gt_atTop (0:ℝ)] with n R A
  unfold tilted
  change a n/2≤a n*_
  nlinarith only [mul_le_mul_of_nonneg_left R.le A.le]
theorem tilt_small (H:Regime a c):Tendsto (fun n:ℕ↦tilted n (a n)/n) atTop (𝓝 0):=by
  have T:=(ratio_zero H).mul (tiltRatio H)
  simp only [zero_mul] at T
  refine T.congr ?_
  intro n;unfold tilted;ring
theorem shift_small (H:Regime a c):
    Tendsto (fun n:ℕ↦(tilted n (a n)-a n)^2/n) atTop (𝓝 0):=by
  have T: Tendsto (fun n:ℕ↦(a n)^3/(n:ℝ)^2*(a n/n)/4) atTop (𝓝 0):=by
    simpa using ((H.cube.mul (ratio_zero H)).div_const 4)
  apply squeeze_zero' (Eventually.of_forall (fun n↦by positivity)) _ T
  filter_upwards [eventually_ge_atTop 1,H.high.eventually_gt_atTop (0:ℝ)] with n N A
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have E:0≤a n-tilted n (a n):=by
    unfold tilted
    have X:exp (-a n/(2*n))≤1:=exp_le_one_iff.mpr (by rw [neg_div];exact neg_nonpos.mpr (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left X A.le]
  have L:a n-tilted n (a n)≤(a n)^2/(2*n):=by
    unfold tilted
    have X:=mul_le_mul_of_nonneg_left (add_one_le_exp (-a n/(2*n))) A.le
    have E:(a n)*( -a n/(2*n)+1)=a n-(a n)^2/(2*n):=by ring
    rw [E] at X
    linarith only [X]
  have F:=pow_le_pow_left₀ E L 2
  have Y:=div_le_div_of_nonneg_right F P.le
  convert Y using 1 <;> ring
theorem average_limit (H:Regime a c):
    Tendsto (fun n:ℕ↦average n (a n)) atTop (𝓝 (exp (-c/6))):=by
  have T:Tendsto (fun n:ℕ↦target n (a n)) atTop (𝓝 (exp (-c/6))):=by
    have Q:=(H.cube.neg.div_const 6).rexp
    exact Q.congr (fun n↦by unfold target;congr 1;ring)
  have E:Tendsto (fun n:ℕ↦error n (a n)+8*(tilted n (a n)/n)+2*((tilted n (a n)-a n)^2/n)) atTop (𝓝 0):=by
    simpa using ((error_zero H).add ((tilt_small H).const_mul 8)).add ((shift_small H).const_mul 2)
  suffices D:Tendsto (fun n:ℕ↦average n (a n)-target n (a n)) atTop (𝓝 0) by
    simpa using D.add T
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun n↦abs_nonneg _)) _ E
  filter_upwards [eventually_ge_atTop 1,H.high.eventually_gt_atTop (0:ℝ),
    (radius_ratio H).eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n N A U
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have G:radius n (a n)≤(n:ℝ)/2:=by
    have J:=(div_lt_iff₀ P).mp U
    linarith
  have B:=average_bound (by omega : 0<n) A.le G
  convert B using 1 <;> ring
#print axioms average_limit
end AdS5CFT4.Localization.WilsonDoubleScale
