import AdS5CFT4.Gauge.HyperbolicShockExpansion
import AdS5CFT4.Gauge.HyperbolicShockChord
/-! The actual horizon source mass depends on h. Curved-space radial
spreading adds one to the inverse attenuation exponent. These are
classical boosted source characteristics, not an all-operator OTOC. -/
noncomputable section
namespace AdS5CFT4.Gauge.HyperbolicShock
open Real Filter Set
open AdS5CFT4.Localization.ReplicaBlackHole
open scoped Topology
def decayRate(h:ℝ):ℝ:=sqrt (6*h^2-2)
def speed(h:ℝ):ℝ:=kap h/(decayRate h+1)
def boosted(h t ρ:ℝ):ℝ:=exp (kap h*t)*radialGreen (decayRate h) ρ
theorem rate_valid {h:ℝ}(d:Domain h):
    1<decayRate h ∧ decayRate h^2-1=screenSq d:=by
  have N:1<6*h^2-2:=by linarith [d.np]
  constructor
  · unfold decayRate
    simpa using sqrt_lt_sqrt (show 0≤(1:ℝ) by norm_num) N
  · unfold decayRate
    rw [sq_sqrt (by linarith),actual_screen d]
    ring
theorem radial_physical {h:ℝ}(d:Domain h)(ρ:ℝ)(hp:0<ρ):
    deriv (fun r=>AdS5CFT4.SUSY.ShockH3.area r*deriv (radialGreen (decayRate h)) r) ρ=
      screenSq d*AdS5CFT4.SUSY.ShockH3.area ρ*radialGreen (decayRate h) ρ:=by
  rw [radial_equation _ hp,(rate_valid d).2]
theorem vacuum_front:speed (H 1)=1/3 ∧ decayRate (H 1)=2:=by
  rw [one];norm_num [speed,kap,decayRate,show sqrt (4:ℝ)=2 by norm_num]
theorem hyperbolic_ray_growth {h:ℝ}(d:Domain h){c:ℝ}(hc:0<c):
    Tendsto (fun t:ℝ=>log (boosted h t (c*t))/t) atTop (𝓝 (kap h-(decayRate h+1)*c)):=by
  have P:∀t>0,0<1-exp (-2*(c*t)):=by
    intro t ht
    exact sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [mul_pos hc ht]))
  have E(t:ℝ)(ht:0<t):log (boosted h t (c*t))/t=
      kap h-(decayRate h+1)*c-(log (2*π)+log (1-exp (-2*(c*t))))/t:=by
    have Q:0<c*t:=mul_pos hc ht
    have S:4*π*sinh (c*t)=2*π*exp (c*t)*(1-exp (-2*(c*t))):=by
      rw [sinh_eq,show -2*(c*t)= -(c*t)+-(c*t) by ring,exp_add]
      have A:exp (c*t)*exp (-(c*t))=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
      linear_combination 2*π*exp (-(c*t))*A
    unfold boosted radialGreen
    rw [S,log_mul (exp_pos _).ne' (by positivity [P t ht]),
      log_exp,log_div (exp_pos _).ne' (by positivity [P t ht]),log_exp,
      log_mul (by positivity) (P t ht).ne',log_mul (by positivity) (exp_pos _).ne',log_exp]
    field_simp [ht.ne'] <;>ring
  have A:Tendsto (fun t:ℝ=>exp (-2*(c*t))) atTop (𝓝 0):=by
    have T:Tendsto (fun t:ℝ=>(-2*c)*t) atTop atBot:=tendsto_id.const_mul_atTop_of_neg (by linarith)
    apply (tendsto_exp_atBot.comp T).congr
    intro t
    change exp ((-2*c)*t)=exp (-2*(c*t))
    rw [show (-2*c)*t= -2*(c*t) by ring]
  have B:Tendsto (fun t=>1-exp (-2*(c*t))) atTop (𝓝 1):=by
    simpa using A.const_sub 1
  have C:Tendsto (fun t=>log (1-exp (-2*(c*t)))) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (continuousAt_log (by norm_num: (1:ℝ)≠0)).tendsto.comp B
  have H:Tendsto (fun t=>(log (2*π)+log (1-exp (-2*(c*t))))/t) atTop (𝓝 0):=
    (C.const_add _).div_atTop tendsto_id
  have Z:=(tendsto_const_nhds (x:=kap h-(decayRate h+1)*c)).sub H
  simpa using Z.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht;exact (E t ht).symm)
theorem front_zero_growth {h:ℝ}(d:Domain h){c:ℝ}(hc:0<c):
    Tendsto (fun t=>log (boosted h t (c*t))/t) atTop (𝓝 0)↔c=speed h:=by
  have S:0<decayRate h+1:=by have :=(rate_valid d).1;linarith
  constructor
  · intro Z;have E:=tendsto_nhds_unique (hyperbolic_ray_growth d hc) Z
    unfold speed
    apply (eq_div_iff S.ne').2
    linarith
  · intro E
    have Z:kap h-(decayRate h+1)*c=0:=by
      rw [E,speed]
      field_simp [S.ne'] <;>ring
    simpa [Z] using hyperbolic_ray_growth d hc
theorem large_black_front:Tendsto speed atTop (𝓝 (2/sqrt 6)):=by
  have I:Tendsto (fun h:ℝ=>h⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have A:Tendsto (fun h:ℝ=>2-h⁻¹^2) atTop (𝓝 2):=by simpa using (I.pow 2).const_sub 2
  have P:Tendsto (fun h:ℝ=>sqrt (6-2*h⁻¹^2)+h⁻¹) atTop (𝓝 (sqrt 6)):=by
    simpa using (((I.pow 2).const_mul 2 |>.const_sub 6).sqrt).add I
  apply (A.div P (by positivity)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with h hh
  have hp:0<h:=by linarith
  have R:0≤6-2*h⁻¹^2:=by
    have D:0<h^2:=sq_pos_of_pos hp
    rw [inv_pow]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ D).2
    change (2:ℝ)≤6*h^2
    have h2:1≤h^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) hp.le,hh.le]
    linarith
  have X:decayRate h=h*sqrt (6-2*h⁻¹^2):=by
    unfold decayRate
    rw [show 6*h^2-2=h^2*(6-2*h⁻¹^2) by field_simp [hp.ne'] <;>ring,
      sqrt_mul (sq_nonneg h),sqrt_sq hp.le]
  change (2-h⁻¹^2)/(sqrt (6-2*h⁻¹^2)+h⁻¹)=speed h
  unfold speed kap
  rw [X]
  field_simp [hp.ne',show sqrt (6-2*h⁻¹^2)+h⁻¹≠0 by positivity,show h*sqrt (6-2*h⁻¹^2)+1≠0 by positivity] <;>ring
theorem planar_limit_square:(2/sqrt (6:ℝ))^2=2/3:=by
  rw [div_pow,sq_sqrt (by norm_num)]
  norm_num
#print axioms radial_physical
#print axioms hyperbolic_ray_growth
#print axioms front_zero_growth
#print axioms large_black_front
end AdS5CFT4.Gauge.HyperbolicShock
