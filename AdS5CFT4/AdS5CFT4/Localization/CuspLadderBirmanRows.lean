import Mathlib
/-! Actual exponential Birman–Schwinger kernel on a finite probability
measure. Its row is a vector of the real Hilbert space L²(μ); the
row-family is continuous (including its coupling parameter) and
vanishes in L² at spatial infinity. These statements concern actual
measured L² functions, not a finite spatial discretization. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace AdS5CFT4.Localization.LadderBirman

abbrev Hilbert(μ:Measure ℝ):=Lp ℝ 2 μ
def kernel(a x y:ℝ):ℝ:=Real.exp (-(|a| * |x-y|))

lemma kernel_pos(a x y:ℝ):0<kernel a x y:=Real.exp_pos _
lemma kernel_le(a x y:ℝ):kernel a x y≤1:=Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
lemma kernel_symm(a x y:ℝ):kernel a x y=kernel a y x:=by unfold kernel;rw [abs_sub_comm]
lemma kernel_cont(a x:ℝ):Continuous (kernel a x):=by unfold kernel;fun_prop
lemma kernel_joint(y:ℝ):Continuous (fun p:ℝ×ℝ=>kernel p.1 p.2 y):=by unfold kernel;fun_prop

variable (μ:Measure ℝ) [IsProbabilityMeasure μ]

lemma probability_mass:measureUnivNNReal μ=1:=by
  apply NNReal.eq
  unfold measureUnivNNReal
  rw [measure_univ]
  simp

lemma unit_mem(f:ℝ→ℝ)(M:AEStronglyMeasurable f μ)(C:ℝ)(B:∀ᵐy ∂μ,‖f y‖≤C):
    MemLp f 2 μ:=MemLp.of_bound M C B

lemma prob_norm_bound(f:Hilbert μ)(C:ℝ)(P:0≤C)(B:∀ᵐy ∂μ,‖f y‖≤C):
    ‖f‖≤C:=by
  have E:=Lp.norm_le_of_ae_bound P B
  rw [probability_mass μ] at E
  simpa using E

lemma row_mem(a x:ℝ):MemLp (kernel a x) 2 μ:=by
  apply MemLp.of_bound (kernel_cont a x).aestronglyMeasurable 1
  apply ae_of_all
  intro y
  rw [Real.norm_of_nonneg (kernel_pos a x y).le]
  exact kernel_le a x y

def row(a x:ℝ):Hilbert μ:=(row_mem μ a x).toLp (kernel a x)

lemma row_ae(a x:ℝ):(row μ a x:ℝ→ℝ)=ᵐ[μ]kernel a x:=MemLp.coeFn_toLp _

lemma row_norm(a x:ℝ):‖row μ a x‖≤1:=by
  apply prob_norm_bound μ _ 1 (by norm_num)
  filter_upwards [row_ae μ a x] with y Y
  rw [Y,Real.norm_of_nonneg (kernel_pos a x y).le]
  exact kernel_le a x y

lemma norm_sq_measure(f:Hilbert μ):‖f‖^2=∫y,f y^2 ∂μ:=by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change inner ℝ (f y) (f y)=f y^2
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

lemma row_norm_sq(a x b z:ℝ):
    ‖row μ a x-row μ b z‖^2=∫y,(kernel a x y-kernel b z y)^2 ∂μ:=by
  rw [norm_sq_measure]
  apply integral_congr_ae
  filter_upwards [row_ae μ a x,row_ae μ b z,Lp.coeFn_sub (row μ a x) (row μ b z)] with y A B C
  rw [C]
  simp only [Pi.sub_apply,A,B]

lemma row_norm_sq_zero(a x:ℝ):‖row μ a x‖^2=∫y,(kernel a x y)^2 ∂μ:=by
  rw [norm_sq_measure]
  apply integral_congr_ae
  filter_upwards [row_ae μ a x] with y Y
  rw [Y]

lemma row_sq_bound(a x b z y:ℝ):‖(kernel a x y-kernel b z y)^2‖≤4:=by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have E:|kernel a x y-kernel b z y|≤2:=
    (abs_sub _ _).trans (by rw [abs_of_pos (kernel_pos a x y),abs_of_pos (kernel_pos b z y)]
                            linarith [kernel_le a x y,kernel_le b z y])
  have L:=pow_le_pow_left₀ (abs_nonneg _) E 2
  simpa only [sq_abs,show (2:ℝ)^2=4 by norm_num] using L

theorem row_joint_cont:Continuous (fun p:ℝ×ℝ=>row μ p.1 p.2):=by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have T:Tendsto (fun q:ℝ×ℝ=>‖row μ q.1 q.2-row μ p.1 p.2‖^2) (𝓝 p) (𝓝 0):=by
    simp_rw [row_norm_sq]
    have L:Tendsto (fun q:ℝ×ℝ=>∫y,(kernel q.1 q.2 y-kernel p.1 p.2 y)^2 ∂μ)
       (𝓝 p) (𝓝 (∫_y:ℝ,(0:ℝ) ∂μ)):=by
      apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>4)
      · exact Eventually.of_forall (fun q=>((kernel_cont q.1 q.2).sub (kernel_cont p.1 p.2)).pow 2 |>.aestronglyMeasurable)
      · exact Eventually.of_forall (fun q=>ae_of_all _ (row_sq_bound q.1 q.2 p.1 p.2))
      · exact integrable_const _
      · apply ae_of_all
        intro y
        have U:Tendsto (fun q:ℝ×ℝ=>kernel q.1 q.2 y-kernel p.1 p.2 y) (𝓝 p) (𝓝 (kernel p.1 p.2 y-kernel p.1 p.2 y)):=
          ((kernel_joint y).continuousAt (x:=p)).tendsto.sub tendsto_const_nhds
        simpa using U.pow 2
    simpa using L
  have S:=Real.continuous_sqrt.continuousAt.tendsto.comp T
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using S

lemma kernel_top(a y:ℝ)(A:0<a):Tendsto (fun x:ℝ=>kernel a x y) atTop (𝓝 0):=by
  unfold kernel
  have K:Tendsto (fun x:ℝ=>-(|a| * |x-y|)) atTop atBot:=by
    have T:Tendsto (fun x:ℝ=>x-y) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_id
    have H:Tendsto (fun x:ℝ=>|x-y|) atTop atTop:=by
      apply T.congr'
      filter_upwards [eventually_ge_atTop y] with x X
      exact (abs_of_nonneg (sub_nonneg.mpr X)).symm
    rw [abs_of_pos A]
    exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop A H)
  exact Real.tendsto_exp_atBot.comp K

lemma kernel_bot(a y:ℝ)(A:0<a):Tendsto (fun x:ℝ=>kernel a x y) atBot (𝓝 0):=by
  have K: (fun x:ℝ=>kernel a x y)=(fun x:ℝ=>kernel a (-x) (-y)):=by
    funext x;unfold kernel
    rw [show -x - -y = -(x-y) by ring,abs_neg]
  rw [K]
  exact (kernel_top a (-y) A).comp tendsto_neg_atBot_atTop

lemma row_tail(a:ℝ)(A:0<a)(l:Filter ℝ)[l.IsCountablyGenerated]
    (T:∀y:ℝ,Tendsto (fun x:ℝ=>kernel a x y) l (𝓝 0)):
    Tendsto (row μ a) l (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have L:Tendsto (fun x:ℝ=>‖row μ a x‖^2) l (𝓝 0):=by
    simp_rw [row_norm_sq_zero]
    have R:Tendsto (fun x:ℝ=>∫y,kernel a x y^2 ∂μ) l (𝓝 (∫_y:ℝ,(0:ℝ) ∂μ)):=by
      apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>1)
      · exact Eventually.of_forall (fun x=>((kernel_cont a x).pow 2).aestronglyMeasurable)
      · exact Eventually.of_forall (fun x=>ae_of_all _ (fun y=>by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (kernel_pos a x y).le (kernel_le a x y)))
      · exact integrable_const _
      · exact ae_of_all _ (fun y=>by simpa using (T y).pow 2)
    simpa using R
  have H:=Real.continuous_sqrt.continuousAt.tendsto.comp L
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using H

theorem row_atTop(a:ℝ)(A:0<a):Tendsto (row μ a) atTop (𝓝 0):=row_tail μ a A atTop (fun y=>kernel_top a y A)
theorem row_atBot(a:ℝ)(A:0<a):Tendsto (row μ a) atBot (𝓝 0):=row_tail μ a A atBot (fun y=>kernel_bot a y A)

#print axioms row_joint_cont
#print axioms row_atTop
#print axioms row_atBot
end AdS5CFT4.Localization.LadderBirman
