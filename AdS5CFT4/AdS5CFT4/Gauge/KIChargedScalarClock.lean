import AdS5CFT4.Gauge.KIChargedScalarPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Actual charged tortoise from the physical radial metric:
  dT/du=1/f, T(0)=0, T→∞ at nonextremal horizon.
No frequency-domain damping is built into the definition. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged
open Real Complex Filter Set MeasureTheory
open scoped Topology
def T(P:Parameters)(u:ℝ):ℝ:=∫ s in (0:ℝ)..u, 1/black P s
theorem black_zero(P:Parameters):black P 0=1:=by simp [black]
theorem black_one(P:Parameters):black P 1=0:=by simp [black,C_eq]
theorem black_cont(P:Parameters):Continuous (black P):=by unfold black;fun_prop
theorem black_pos_closed(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈Ico 0 1):0<black P u:=by
  by_cases H:u=0
  · simp [H,black_zero]
  · exact black_pos P hA ⟨lt_of_le_of_ne hu.1 (Ne.symm H),hu.2⟩
theorem invContinuous(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈Ico 0 1):
    ContinuousAt (fun s=>1/black P s) u:=
  continuousAt_const.div (black_cont P).continuousAt (black_pos_closed P hA hu).ne'
theorem T_jet(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈Ico 0 1):
    HasDerivAt (T P) (1/black P u) u:=by
  have I:ContinuousOn (fun s=>1/black P s) (uIcc 0 u):=by
    intro s hs
    rw [uIcc_of_le hu.1] at hs
    exact (invContinuous P hA ⟨hs.1,hs.2.trans_lt hu.2⟩).continuousWithinAt
  have M:Measurable (fun s=>1/black P s):=measurable_const.div (black_cont P).measurable
  exact intervalIntegral.integral_hasDerivAt_right I.intervalIntegrable
    M.stronglyMeasurable.stronglyMeasurableAtFilter (invContinuous P hA hu)
theorem actual_upper_lapse(P:Parameters){u:ℝ}(hu:u∈Ico 0 1):
    black P u≤4*(1-u):=by
  have h2:u^2≤1:=(pow_lt_one₀ hu.1 hu.2 (by norm_num)).le
  have A0:=A_nn P
  have N:0≤1-u:=by linarith [hu.2]
  have L:0≤1+u:=by linarith [hu.1]
  have M:1+u^2-A P*u^4≤2:=by nlinarith only [h2,mul_nonneg A0 (pow_nonneg hu.1 4)]
  rw [black_factor]
  calc (1-u^2)*(1+u^2-A P*u^4)≤(1-u^2)*2:=
      mul_le_mul_of_nonneg_left M (sub_nonneg.mpr h2)
    _≤4*(1-u):=by nlinarith only [mul_nonneg N N]
theorem T_lower(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈Ico 0 1):
    -Real.log (1-u)/4≤T P u:=by
  let F:=fun s=>T P s+Real.log (1-s)/4
  have J:∀s∈Ico (0:ℝ) 1,HasDerivAt F (1/black P s-1/(4*(1-s))) s:=by
    intro s hs
    have N:1-s≠0:=by linarith [hs.2]
    have D:=(((hasDerivAt_id' s).const_sub 1).log N).div_const 4
    apply ((T_jet P hA hs).add D).congr_deriv
    field_simp [N] <;> ring
  have M:MonotoneOn F (Ico (0:ℝ) 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) (fun s hs=>(J s hs).continuousAt.continuousWithinAt)
    · intro s hs
      have K: s∈Ico (0:ℝ) 1:=interior_subset hs
      exact (J s K).differentiableAt.differentiableWithinAt
    · intro s hs
      have K:s∈Ico (0:ℝ) 1:=interior_subset hs
      rw [(J s K).deriv]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (black_pos_closed P hA K) (actual_upper_lapse P K))
  have Z:F 0=0:=by simp [F,T]
  have H:=M (show (0:ℝ)∈Ico 0 1 by norm_num) hu hu.1
  rw [Z] at H
  dsimp [F] at H
  linarith
theorem T_horizon(P:Parameters)(hA:A P<2):Tendsto (T P) (𝓝[<] (1:ℝ)) atTop:=by
  have B:Tendsto (fun s:ℝ=>1-s) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:Continuous (fun s:ℝ=>1-s):=by fun_prop
      simpa using C.continuousAt (x:=(1:ℝ)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs:s<1)
      exact sub_pos.mpr hs
  have L:=tendsto_log_nhdsGT_zero.comp B
  have K:=L.const_mul_atBot_of_neg (show (-1/4:ℝ)<0 by norm_num)
  refine tendsto_atTop_mono' _ ?_ K
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with s hs h0
  have E:=T_lower P hA ⟨h0.le,hs⟩
  change (-1/4:ℝ)*Real.log (1-s)≤T P s
  linarith
def clock(P:Parameters)(q:ℂ)(u:ℝ):ℂ:=Complex.exp (q*(T P u:ℂ))
theorem clock_d(P:Parameters)(hA:A P<2)(q:ℂ){u:ℝ}(hu:u∈exterior):
    HasDerivAt (clock P q) (q/(black P u:ℂ)*clock P q u) u:=by
  apply (((T_jet P hA ⟨hu.1.le,hu.2⟩).ofReal_comp.const_mul q).cexp).congr_deriv
  unfold clock;push_cast;ring
theorem clock_inverse(P:Parameters)(q:ℂ)(u:ℝ):clock P (-q) u*clock P q u=1:=by
  unfold clock
  rw [←Complex.exp_add,show (-q)*(T P u:ℂ)+q*(T P u:ℂ)=0 by ring,Complex.exp_zero]
theorem clock_decay(P:Parameters)(hA:A P<2){q:ℂ}(hq:0<q.re):
    Tendsto (clock P (-q)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have K:=Real.tendsto_exp_atBot.comp ((T_horizon P hA).const_mul_atTop_of_neg (neg_lt_zero.mpr hq))
  apply K.congr
  intro u;simp [clock,Complex.norm_exp,Complex.mul_re]
#print axioms T_jet
#print axioms T_horizon
#print axioms clock_decay
end AdS5CFT4.Gauge.KICharged
