import AdS5CFT4.Localization.CuspLadderBirmanCompact
/-! Actual continuous dependence on the inverse decay length. The
operator-norm difference is dominated by the L² norm of its
row differences (a measured Hilbert–Schmidt bound). Hence even
a=0, the rank-one constant kernel, is a valid operator limit. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace AdS5CFT4.Localization.LadderBirman
variable (μ:Measure ℝ) [IsProbabilityMeasure μ]

def rowDistance(a b:ℝ):ℝ:=∫x,‖row μ a x-row μ b x‖^2 ∂μ
lemma row_dist_integrable(a b:ℝ):Integrable (fun x=>‖row μ a x-row μ b x‖^2) μ:=by
  apply Integrable.mono' (integrable_const (4:ℝ))
    (((row_cont μ a).sub (row_cont μ b)).norm.pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖‖row μ a x-row μ b x‖^2‖≤4
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have E:‖row μ a x-row μ b x‖≤2:=(norm_sub_le _ _).trans (by linarith [row_norm μ a x,row_norm μ b x])
  simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) E 2

lemma row_distance_nonneg(a b:ℝ):0≤rowDistance μ a b:=integral_nonneg (fun x=>sq_nonneg _)

lemma operator_diff_vec(a b:ℝ)(f:Hilbert μ):
    ‖operator μ a f-operator μ b f‖^2≤rowDistance μ a b*‖f‖^2:=by
  rw [norm_sq_measure,rowDistance,←integral_mul_const]
  apply integral_mono_ae
  · have I:=MeasureTheory.L2.integrable_inner (𝕜:=ℝ) (operator μ a f-operator μ b f) (operator μ a f-operator μ b f)
    apply I.congr
    apply ae_of_all
    intro x
    change inner ℝ ((operator μ a f-operator μ b f) x) ((operator μ a f-operator μ b f) x)=((operator μ a f-operator μ b f) x)^2
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  · exact (row_dist_integrable μ a b).mul_const _
  · filter_upwards [Lp.coeFn_sub (operator μ a f) (operator μ b f),operator_ae μ a f,operator_ae μ b f] with x X A B
    rw [X]
    simp only [Pi.sub_apply,A,B,action,←inner_sub_left]
    have H:=norm_inner_le_norm (𝕜:=ℝ) (row μ a x-row μ b x) f
    rw [Real.norm_eq_abs] at H
    have Q:=pow_le_pow_left₀ (abs_nonneg _) H 2
    simpa only [sq_abs,mul_pow] using Q

theorem operator_diff_norm(a b:ℝ):‖operator μ a-operator μ b‖≤Real.sqrt (rowDistance μ a b):=by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  change ‖operator μ a f-operator μ b f‖≤Real.sqrt (rowDistance μ a b)*‖f‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow,Real.sq_sqrt (row_distance_nonneg μ a b)]
  exact operator_diff_vec μ a b f

lemma row_distance_self(b:ℝ):Tendsto (fun a:ℝ=>rowDistance μ a b) (𝓝 b) (𝓝 0):=by
  unfold rowDistance
  have R:Tendsto (fun a:ℝ=>∫x,‖row μ a x-row μ b x‖^2 ∂μ) (𝓝 b) (𝓝 (∫_x:ℝ,(0:ℝ) ∂μ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>4)
    · exact Eventually.of_forall (fun a=>(row_dist_integrable μ a b).aestronglyMeasurable)
    · exact Eventually.of_forall (fun a=>ae_of_all _ (fun x=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have E:‖row μ a x-row μ b x‖≤2:=(norm_sub_le _ _).trans (by linarith [row_norm μ a x,row_norm μ b x])
        simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) E 2))
    · exact integrable_const _
    · apply ae_of_all
      intro x
      have C:Continuous (fun a:ℝ=>row μ a x):=by
        have M:Continuous (fun a:ℝ=>(a,x)):=continuous_id.prodMk continuous_const
        have N:Continuous (fun a:ℝ=>row μ (a,x).1 (a,x).2):=(row_joint_cont μ).comp M
        exact N
      have U:Continuous (fun a:ℝ=>‖row μ a x-row μ b x‖^2):=((C.sub continuous_const).norm.pow 2)
      have T:=U.continuousAt (x:=b) |>.tendsto
      simpa using T
  simpa using R

theorem operator_cont:Continuous (operator μ):=by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have L:=Real.continuous_sqrt.continuousAt.tendsto.comp (row_distance_self μ b)
  have Q:Tendsto (fun a:ℝ=>Real.sqrt (rowDistance μ a b)) (𝓝 b) (𝓝 0):=by simpa only [Function.comp_def,Real.sqrt_zero] using L
  exact squeeze_zero (fun _=>norm_nonneg _) (fun a=>operator_diff_norm μ a b) Q

def oneVector:Hilbert μ:=(memLp_const (μ:=μ) (p:=2) (1:ℝ)).toLp (fun _=>1)
lemma oneVector_ae:(oneVector μ:ℝ→ℝ)=ᵐ[μ](fun _=>1):=MemLp.coeFn_toLp _
lemma oneVector_norm:‖oneVector μ‖=1:=by
  have E:‖oneVector μ‖^2=1:=by
    rw [norm_sq_measure]
    have H:(∫x,(oneVector μ x)^2 ∂μ)=(∫_x:ℝ,(1:ℝ) ∂μ):=by
      apply integral_congr_ae
      filter_upwards [oneVector_ae μ] with x X
      rw [X]
      norm_num
    rw [H]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by simpa using E)

lemma zero_action(x:ℝ):action μ 0 (oneVector μ) x=1:=by
  rw [actual_action]
  have E:(∫y,kernel 0 x y*oneVector μ y ∂μ)=(∫_y:ℝ,(1:ℝ) ∂μ):=by
    apply integral_congr_ae
    filter_upwards [oneVector_ae μ] with y Y
    rw [Y]
    simp [kernel]
  rw [E]
  simp

theorem zero_operator_norm:‖operator μ 0‖=1:=by
  have H:operator μ 0 (oneVector μ)=oneVector μ:=by
    apply Lp.ext
    filter_upwards [operator_ae μ 0 (oneVector μ),oneVector_ae μ] with x X Y
    rw [X,Y]
    exact zero_action μ x
  have L:‖operator μ 0 (oneVector μ)‖≤‖operator μ 0‖*‖oneVector μ‖:=(operator μ 0).le_opNorm _
  rw [H,oneVector_norm] at L
  exact le_antisymm (operator_norm μ 0) (by simpa using L)

#print axioms operator_diff_norm
#print axioms operator_cont
#print axioms zero_operator_norm
end AdS5CFT4.Localization.LadderBirman
