import AdS5CFT4.Gauge.JanusTTTrial
/-! Quantitative near-critical spin-two trapping in the selected
static radial Sturm quadratic form. The regular family has no
source-free massless mode; nevertheless its compact trial Rayleigh
quotient becomes arbitrarily small. No spectral realization assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTT
open AdS5CFT4.Gauge.JanusTau Real Filter Set MeasureTheory
open scoped Topology Interval
lemma mass_nonneg {t:ℝ}(ht:1≤t)(hu:t<4/3){v:ℝ}(hv:v∈Icc (0:ℝ) (1/2)):
    0≤mChart t v*(bump v)^2:=by
  have P:=chart_pos ht hu hv
  unfold mChart
  exact mul_nonneg (div_nonneg (sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))) (sq_nonneg _)
theorem mass_log_lower {t e:ℝ}(ht:1≤t)(hu:t<4/3)(he:0<e)(he1:e≤1/4)(collar:lowerQ t≤e^2):
    (1/16)*(∫v in e..(1/4:ℝ),1/v)≤mass t:=by
  have J:ContinuousOn (fun v=>mChart t v*(bump v)^2) (Icc 0 (1/2)):=mass_cont ht hu
  have I:IntervalIntegrable (fun v=>mChart t v*(bump v)^2) volume 0 (1/2):=
    (J.mono (by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/2)])).intervalIntegrable
  have C:IntervalIntegrable (fun v=>mChart t v*(bump v)^2) volume e (1/4):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he1]
    apply J.mono
    intro v hv;exact ⟨he.le.trans hv.1,hv.2.trans (by norm_num)⟩
  have R:IntervalIntegrable (fun v:ℝ=>1/v) volume e (1/4):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he1]
    exact continuousOn_const.div continuousOn_id (fun v hv=>(he.trans_le hv.1).ne')
  have E:∀v∈Icc e (1/4:ℝ),(1/16)*(1/v)≤mChart t v*(bump v)^2:=by
    intro v hv
    have vp:0<v:=he.trans_le hv.1
    have hV:v∈Icc (0:ℝ) 1:=⟨vp.le,hv.2.trans (by norm_num)⟩
    have H:=chart_pos ht hu (show v∈Icc (0:ℝ) (1/2) from ⟨vp.le,hv.2.trans (by norm_num)⟩)
    have eq:e^2≤v^2:=pow_le_pow_left₀ he.le hv.1 2
    have Q:normQ t v≤4*v^2:=by
      nlinarith only [normQ_collar_upper ht hu hV,collar,eq,sq_nonneg v]
    have S:sqrt (normQ t v)≤2*v:=by
      rw [←sqrt_sq (show 0≤2*v by positivity)]
      apply sqrt_le_sqrt
      nlinarith
    have T:1≤sqrt t:=by simpa using sqrt_le_sqrt ht
    have Y:yChart t v≤4/3:=by
      unfold yChart
      have t0:0<t:=by linarith
      nlinarith [mul_nonneg t0.le (sq_nonneg v)]
    have Y2:yChart t v^2≤2:=by
      nlinarith [mul_le_mul_of_nonneg_right Y H.1.le]
    have W:3/4≤1-4*v^2:=by nlinarith [mul_le_mul_of_nonneg_left hv.2 vp.le]
    have B:1/4≤(bump v)^2:=by
      unfold bump
      have H1:9/16≤(1-4*v^2)^2:=by nlinarith [mul_le_mul_of_nonneg_right W (show 0≤1-4*v^2 by linarith)]
      have H2:(9/16:ℝ)^2≤((1-4*v^2)^2)^2:=pow_le_pow_left₀ (by norm_num) H1 2
      linarith
    have SP:0<sqrt (normQ t v):=sqrt_pos.2 H.2
    have D:0<yChart t v^2*sqrt (normQ t v):=mul_pos (sq_pos_of_pos H.1) SP
    have K:yChart t v^2*sqrt (normQ t v)≤4*v:=by
      calc
        _≤2*sqrt (normQ t v):=mul_le_mul_of_nonneg_right Y2 SP.le
        _≤_:=by linarith
    have M:(1:ℝ)/(4*v)≤mChart t v:=by
      unfold mChart
      apply (div_le_div_iff₀ (by positivity) D).2
      have U:=mul_le_mul_of_nonneg_right T (show 0≤4*v by positivity)
      linarith
    calc
      _=1/(4*v)*(1/4):=by ring
      _≤mChart t v*(1/4):=mul_le_mul_of_nonneg_right M (by norm_num)
      _≤_:=mul_le_mul_of_nonneg_left B (le_trans (by positivity) M)
  have J1:=intervalIntegral.integral_mono_on he1 (R.const_mul (1/16)) C E
  rw [intervalIntegral.integral_const_mul] at J1
  apply J1.trans
  apply intervalIntegral.integral_mono_interval he.le he1 (by norm_num) _ I
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with v hv
  exact mass_nonneg ht hu ⟨hv.1.le,hv.2⟩
theorem mass_critical:Tendsto mass (𝓝[<] (4/3:ℝ)) atTop:=by
  apply tendsto_atTop.2
  intro M
  let e:=exp (-32*(|M|+1))/4
  have e0:0<e:=by unfold e;positivity
  have e1:e≤1/4:=by
    have H:exp (-32*(|M|+1))≤1:=exp_le_one_iff.mpr (by linarith [abs_nonneg M])
    unfold e;linarith
  let t0:ℝ:=4/(3+e^2)
  have P:0<t0:=by unfold t0;positivity
  have T:1≤t0:=by
    unfold t0;apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left e1 e0.le]
  have R:t0<4/3:=by
    unfold t0;apply (div_lt_iff₀ (by positivity)).2
    nlinarith [sq_pos_of_pos e0]
  have I:(∫v in e..(1/4:ℝ),1/v)=32*(|M|+1):=by
    simp only [one_div]
    rw [integral_inv_of_pos e0 (by norm_num:0<(4:ℝ)⁻¹),show (4:ℝ)⁻¹=1/4 by norm_num]
    have X:(1/4:ℝ)/e=exp (32*(|M|+1)):=by
      unfold e
      rw [show -32*(|M|+1)= -(32*(|M|+1)) by ring,exp_neg]
      field_simp [(exp_pos _).ne']
    rw [X,log_exp]
  filter_upwards [self_mem_nhdsWithin (s:=Iio (4/3:ℝ)),mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds R)] with t hu he
  have hp:0<t:=P.trans he
  have H:lowerQ t≤e^2:=by
    unfold lowerQ
    apply (div_le_iff₀ hp).2
    have x:4<t*(3+e^2):=(div_lt_iff₀ (by positivity)).mp he
    linarith
  have B:=mass_log_lower (T.trans he.le) hu e0 e1 H
  rw [I] at B
  linarith [le_abs_self M,abs_nonneg M]
theorem rayleigh_critical:Tendsto rayleigh (𝓝[<] (4/3:ℝ)) (𝓝 0):=by
  have B:∀ᶠ t in 𝓝[<] (4/3:ℝ),0≤energy t ∧ energy t≤128/3:=by
    filter_upwards [self_mem_nhdsWithin (s:=Iio (4/3:ℝ)),mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num: (1:ℝ)<4/3))] with t ht h1
    exact energy_bound h1.le ht
  have P:∀ᶠ t in 𝓝[<] (4/3:ℝ),0<mass t:=
    mass_critical.eventually (eventually_gt_atTop 0)
  have U:Tendsto (fun t=>(128/3:ℝ)/mass t) (𝓝[<] (4/3:ℝ)) (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp mass_critical).const_mul (128/3:ℝ)
  refine squeeze_zero' ?_ ?_ U
  · filter_upwards [B,P] with t ht p
    exact div_nonneg ht.1 p.le
  · filter_upwards [B,P] with t ht p
    exact div_le_div_of_nonneg_right ht.2 p.le
#print axioms mass_log_lower
#print axioms mass_critical
#print axioms rayleigh_critical
end AdS5CFT4.Gauge.JanusTT
