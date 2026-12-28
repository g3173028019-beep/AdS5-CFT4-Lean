import AdS5CFT4.Gauge.JanusTauJump
/-! The subcritical seed branch attains all finite dilaton jumps:
actual compact coordinate integral is continuous on every closed
subcritical parameter segment. Its divergence approaching the
double root is proved from an explicit logarithmic lower bound;
no numerical solution or conjectured monotonic extrapolation.
-/
noncomputable section
namespace AdS5CFT4.Gauge.JanusTau
open AdS5CFT4.Protected.DilatonJanus Real Set Filter MeasureTheory
open scoped Topology Interval

theorem lam_mono {s t:ℝ}(hs:1≤s)(h:s≤t):lam s≤lam t:=by
  unfold lam
  have p:0<s:=by linarith
  have q:0<t:=p.trans_le h
  apply (div_le_div_iff₀ p q).mpr
  nlinarith
theorem normQ_mono {s t v:ℝ}(hs:1≤s)(h:s≤t)(hv:v∈Icc (0:ℝ) 1):
    normQ t v≤normQ s v:=by
  unfold normQ
  have W:0≤1+w v+w v^2+w v^3:=by have w0:0≤w v:=(w_bounds hv).1;positivity
  linarith only [mul_le_mul_of_nonneg_right (lam_mono hs h) W]
theorem normKernel_bound {t b v:ℝ}(ht:1≤t)(h:t≤b)(hb:b<4/3)(hv:v∈Icc (0:ℝ) 1):
    ‖normKernel t v‖≤1/sqrt (lowerQ b):=by
  have bl:1≤b:=ht.trans h
  have H:lowerQ b≤normQ t v:=(normQ_lower bl hb hv).trans (normQ_mono ht h hv)
  rw [Real.norm_eq_abs,abs_of_nonneg (normKernel_nonneg hv)]
  unfold normKernel
  have p:0<sqrt (lowerQ b):=sqrt_pos.2 (positive_lowerQ bl hb)
  have q:0<sqrt (normQ t v):=sqrt_pos.2 (normQ_positive ht (h.trans_lt hb) hv)
  have R:sqrt (lowerQ b)≤sqrt (normQ t v):=sqrt_le_sqrt H
  calc
    _≤1/sqrt (normQ t v):=div_le_div_of_nonneg_right (w_bounds hv).2 q.le
    _≤_:=one_div_le_one_div_of_le p R

theorem normalized_cont {b:ℝ}(hb:1≤b)(hb1:b<4/3):
    ContinuousOn normalizedJump (Icc 1 b):=by
  intro t ht
  have t0:0<t:=by linarith [ht.1]
  let F(t:ℝ):ℝ:=∫v,normKernel t v ∂MassThermal.mu
  have E:normalizedJump=(fun t=>2*sqrt (24*lam t)*F t):=by
    funext t;unfold normalizedJump F
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    rfl
  rw [E]
  apply ContinuousWithinAt.mul
  · unfold lam
    have C:ContinuousAt (fun t:ℝ=>(t-1)/t) t:=(continuousAt_id.sub continuousAt_const).div continuousAt_id t0.ne'
    exact ((C.const_mul 24).sqrt.const_mul 2).continuousWithinAt
  · change Tendsto F (𝓝[Icc 1 b] t) (𝓝 (F t))
    apply tendsto_integral_filter_of_dominated_convergence (μ:=MassThermal.mu)
      (fun _=>1/sqrt (lowerQ b))
    · exact Eventually.of_forall fun s=>(show Measurable (normKernel s) by unfold normKernel normQ w;fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s:=Icc 1 b)] with s hs
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with v hv
      exact normKernel_bound hs.1 hs.2 hb1 ⟨hv.1.le,hv.2.le⟩
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with v hv
      have P:0<normQ t v:=normQ_positive ht.1 (ht.2.trans_lt hb1) ⟨hv.1.le,hv.2.le⟩
      have C:ContinuousAt (fun s=>normKernel s v) t:=by
        have L:ContinuousAt lam t:=by unfold lam;exact (continuousAt_id.sub continuousAt_const).div continuousAt_id t0.ne'
        have Q:ContinuousAt (fun s=>normQ s v) t:=by
          unfold normQ;exact continuousAt_const.sub (L.mul continuousAt_const)
        unfold normKernel
        exact continuousAt_const.div Q.sqrt (sqrt_pos.2 P).ne'
      exact C.tendsto.mono_left nhdsWithin_le_nhds

theorem normalized_zero:normalizedJump 1=0:=by unfold normalizedJump lam;simp

theorem normQ_collar_upper {t v:ℝ}(ht:1≤t)(hu:t<4/3)(hv:v∈Icc (0:ℝ) 1):
    normQ t v≤lowerQ t+(3/2)*v^2:=by
  have V:v^2≤1:=by nlinarith [mul_le_mul_of_nonneg_left hv.2 hv.1]
  have E:normQ t v=lowerQ t+lam t*(6*v^2-4*v^4+v^6):=by
    unfold normQ lowerQ lam w
    field_simp [show t≠0 by linarith];ring
  rw [E]
  have h:6*v^2-4*v^4+v^6≤6*v^2:=by
    nlinarith [mul_le_mul_of_nonneg_right V (pow_nonneg hv.1 4),pow_nonneg hv.1 4]
  have L:=lam_bounds ht hu
  have j:=mul_le_mul_of_nonneg_left h L.1
  have k:=mul_le_mul_of_nonneg_right L.2.le (sq_nonneg v)
  nlinarith only [j,k]
theorem actual_log_lower {t e:ℝ}(ht:1≤t)(hu:t<4/3)(he:0<e)(he1:e≤1/2)
    (collar:lowerQ t≤e^2):
    (3/8)*(∫v in e..(1/2:ℝ),1/v)≤∫v in (0:ℝ)..1,normKernel t v:=by
  have I:(IntervalIntegrable (normKernel t) volume 0 1):=
    (normKernel_cont ht hu |>.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have C:IntervalIntegrable (normKernel t) volume e (1/2):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he1]
    apply (normKernel_cont ht hu).mono
    intro v hv;exact ⟨he.le.trans hv.1,hv.2.trans (by norm_num)⟩
  have R:IntervalIntegrable (fun v:ℝ=>1/v) volume e (1/2):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he1]
    exact continuousOn_const.div continuousOn_id (fun v hv=>(he.trans_le hv.1).ne')
  have E:∀v∈Icc e (1/2:ℝ), (3/8)*(1/v)≤normKernel t v:=by
    intro v hv
    have vp:0<v:=he.trans_le hv.1
    have hV:v∈Icc (0:ℝ) 1:=⟨vp.le,hv.2.trans (by norm_num)⟩
    have eq: e^2≤v^2:=pow_le_pow_left₀ he.le hv.1 2
    have Q:normQ t v≤4*v^2:=by have j:=normQ_collar_upper ht hu hV; nlinarith only [j,collar,eq,sq_nonneg v]
    have H:sqrt (normQ t v)≤2*v:=by
      rw [←sqrt_sq (show 0≤2*v by positivity)]
      apply sqrt_le_sqrt
      nlinarith
    have W:3/4≤w v:=by
      unfold w
      nlinarith [mul_le_mul_of_nonneg_left hv.2 vp.le]
    have P:0<sqrt (normQ t v):=sqrt_pos.2 (normQ_positive ht hu hV)
    rw [normKernel]
    calc
      _=(3/4)/(2*v):=by ring
      _≤w v/(2*v):=div_le_div_of_nonneg_right W (by positivity)
      _≤_:=div_le_div_of_nonneg_left (w_bounds hV).1 P H
  have J:=intervalIntegral.integral_mono_on he1 (R.const_mul (3/8)) C E
  rw [intervalIntegral.integral_const_mul] at J
  apply J.trans
  apply intervalIntegral.integral_mono_interval he.le he1 (by norm_num) _ I
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with v hv
  exact normKernel_nonneg ⟨hv.1.le,hv.2⟩
#print axioms normalized_cont
#print axioms actual_log_lower
end AdS5CFT4.Gauge.JanusTau
