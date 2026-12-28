import AdS5CFT4.Perturbative.OctagonSudakovCoefficients
/-! Replace the logistic rapidity by the actual dimensionless
external mass ratio and prove the true one-sided limit.
No sequential limit in an unspecified mass scheme. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Octagon
open Real Set Filter MeasureTheory
open AdS5CFT4.Perturbative.BES (zeta)
open scoped Topology

def correction(h:ℝ):ℝ:=2*log (1+exp (-h))

theorem massRatio_log(h:ℝ):log (massRatio h)= -h-correction h:=by
  unfold massRatio correction
  rw [log_div (by positivity) (by positivity),log_exp,log_pow]
  norm_num

theorem correction_bound(h:ℝ):0≤correction h ∧ correction h≤2*exp (-h):=by
  unfold correction
  constructor
  · have P:1≤1+exp (-h):=by linarith [exp_pos (-h)]
    exact mul_nonneg (by norm_num) (log_nonneg P)
  · have A:=log_le_sub_one_of_pos (by positivity:0<1+exp (-h))
    linarith

theorem correction_rapid:RapidZero correction:=by
  intro n
  have U:Tendsto (fun h:ℝ=>2*(h^n*exp (-h))) atTop (𝓝 0):=by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul 2
  apply squeeze_zero' _ _ U
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with h H
    exact mul_nonneg (pow_nonneg H _) (correction_bound h).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with h H
    calc
      _≤h^n*(2*exp (-h)):=mul_le_mul_of_nonneg_left (correction_bound h).2 (pow_nonneg H _)
      _=_:=by ring

theorem logSq_rapid:
    RapidZero (fun h=>(log (massRatio h))^2-h^2):=by
  have A:RapidZero (fun h=>2*(h^1*correction h)+correction h*correction h):=
    ((correction_rapid.pow_mul 1).const_mul 2).add (correction_rapid.mul correction_rapid)
  convert A using 1
  funext h
  rw [massRatio_log];ring

def massInverse(t:ℝ):ℝ:=(1-sqrt (1-4*t))/(1+sqrt (1-4*t))
def physicalRapidity(t:ℝ):ℝ:= -log (massInverse t)

theorem massInverse_bounds {t:ℝ}(T:0<t)(S:t<1/4):
    0 < massInverse t ∧ massInverse t < 1:=by
  have P:0<sqrt (1-4*t):=sqrt_pos.2 (by linarith)
  have Q:sqrt (1-4*t)<1:=by
    have E:=sq_sqrt (by linarith:0≤1-4*t)
    nlinarith
  unfold massInverse
  constructor
  · exact div_pos (sub_pos.mpr Q) (by positivity)
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith

theorem exact_inverse {t:ℝ}(T:0<t)(S:t<1/4):
    massRatio (physicalRapidity t)=t:=by
  have A:=massInverse_bounds T S
  have R:=sq_sqrt (by linarith:0≤1-4*t)
  unfold massRatio physicalRapidity
  rw [neg_neg,exp_log A.1]
  unfold massInverse
  have P:0<sqrt (1-4*t):=sqrt_pos.2 (by linarith)
  field_simp [show 1+sqrt (1-4*t)≠0 by positivity]
  nlinarith [R]

theorem rapidity_atZero:Tendsto physicalRapidity (𝓝[>] (0:ℝ)) atTop:=by
  have C:ContinuousAt massInverse 0:=by
    unfold massInverse
    have E:Continuous (fun t:ℝ=>sqrt (1-4*t)):=continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_id))
    exact ((continuous_const.sub E).continuousAt).div ((continuous_const.add E).continuousAt) (by norm_num)
  have D:Tendsto massInverse (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have A:Tendsto massInverse (𝓝[>] (0:ℝ)) (𝓝 (massInverse 0)):=C.tendsto.mono_left nhdsWithin_le_nhds
      simpa [massInverse] using A
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1/4))] with t T S
      exact (massInverse_bounds T S).1
  exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp D)

theorem physical1:
    Tendsto (fun t:ℝ=>connected1 t+2*(log t)^2+4*zeta 2) (𝓝[>] 0) (𝓝 0):=by
  have A:RapidZero (fun h=>connected1 (massRatio h)-(-2*h^2-4*zeta 2)+
      2*((log (massRatio h))^2-h^2)):=
    connected1_rapid.add (logSq_rapid.const_mul 2)
  apply (A.limit.comp rapidity_atZero).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1/4))] with t T S
  dsimp only [Function.comp_def]
  rw [exact_inverse T S];ring

theorem physical2:
    Tendsto (fun t:ℝ=>connected2 t-8*zeta 2*(log t)^2-32*zeta 4) (𝓝[>] 0) (𝓝 0):=by
  have A:RapidZero (fun h=>connected2 (massRatio h)-(8*zeta 2*h^2+32*zeta 4)-
      (8*zeta 2)*((log (massRatio h))^2-h^2)):=
    connected2_rapid.sub (logSq_rapid.const_mul (8*zeta 2))
  apply (A.limit.comp rapidity_atZero).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1/4))] with t T S
  dsimp only [Function.comp_def]
  rw [exact_inverse T S];ring

theorem physical3:
    Tendsto (fun t:ℝ=>connected3 t+128*zeta 4*(log t)^2+(1024/3)*zeta 6) (𝓝[>] 0) (𝓝 0):=by
  have A:RapidZero (fun h=>connected3 (massRatio h)-(-128*zeta 4*h^2-(1024/3)*zeta 6)+
      (128*zeta 4)*((log (massRatio h))^2-h^2)):=
    connected3_rapid.add (logSq_rapid.const_mul (128*zeta 4))
  apply (A.limit.comp rapidity_atZero).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1/4))] with t T S
  dsimp only [Function.comp_def]
  rw [exact_inverse T S];ring

#print axioms physical1
#print axioms physical2
#print axioms physical3
end AdS5CFT4.Perturbative.Octagon
