import AdS5CFT4.Localization.CuspLadderBirmanRows
/-! The actual measured exponential kernel is a bounded real-linear
operator of norm at most one on the normalized potential measure,
with continuous pointwise representative and integral pairing. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace AdS5CFT4.Localization.LadderBirman
variable (μ:Measure ℝ) [IsProbabilityMeasure μ]

lemma row_cont(a:ℝ):Continuous (row μ a):=by
  have C:Continuous (fun x:ℝ=>(a,x)):=continuous_const.prodMk continuous_id
  have D:Continuous (fun x:ℝ=>row μ (a,x).1 (a,x).2):=(row_joint_cont μ).comp C
  exact D

def action(a:ℝ)(f:Hilbert μ)(x:ℝ):ℝ:=inner ℝ (row μ a x) f

lemma action_cont(a:ℝ)(f:Hilbert μ):Continuous (action μ a f):=
  (row_cont μ a).inner continuous_const

lemma action_bound(a:ℝ)(f:Hilbert μ)(x:ℝ):‖action μ a f x‖≤‖f‖:=by
  unfold action
  exact (norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_right (row_norm μ a x) (norm_nonneg f))

lemma action_mem(a:ℝ)(f:Hilbert μ):MemLp (action μ a f) 2 μ:=
  MemLp.of_bound (action_cont μ a f).aestronglyMeasurable ‖f‖ (ae_of_all _ (action_bound μ a f))

def applied(a:ℝ)(f:Hilbert μ):Hilbert μ:=(action_mem μ a f).toLp (action μ a f)

lemma applied_ae(a:ℝ)(f:Hilbert μ):
    (applied μ a f:ℝ→ℝ)=ᵐ[μ]action μ a f:=MemLp.coeFn_toLp _

lemma applied_bound(a:ℝ)(f:Hilbert μ):‖applied μ a f‖≤‖f‖:=by
  apply prob_norm_bound μ _ _ (norm_nonneg _)
  filter_upwards [applied_ae μ a f] with x X
  rw [X]
  exact action_bound μ a f x

def operatorLinear(a:ℝ):Hilbert μ→ₗ[ℝ]Hilbert μ where
  toFun:=applied μ a
  map_add' f g:=by
    apply Lp.ext
    filter_upwards [applied_ae μ a (f+g),applied_ae μ a f,applied_ae μ a g,
      Lp.coeFn_add (applied μ a f) (applied μ a g)] with x A B C D
    rw [A,D]
    simp only [Pi.add_apply,B,C,action,inner_add_right]
  map_smul' s f:=by
    apply Lp.ext
    filter_upwards [applied_ae μ a (s • f),applied_ae μ a f,
      Lp.coeFn_smul s (applied μ a f)] with x A B C
    rw [A,RingHom.id_apply,C]
    simp only [Pi.smul_apply,B,action,real_inner_smul_right,smul_eq_mul,RingHom.id_apply]

def operator(a:ℝ):Hilbert μ→L[ℝ]Hilbert μ:=
  (operatorLinear μ a).mkContinuous 1 (fun f=>by
    change ‖applied μ a f‖≤1*‖f‖
    simpa using applied_bound μ a f)

theorem operator_norm(a:ℝ):‖operator μ a‖≤1:=by
  unfold operator
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

lemma operator_apply(a:ℝ)(f:Hilbert μ):operator μ a f=applied μ a f:=rfl

lemma operator_ae(a:ℝ)(f:Hilbert μ):
    (operator μ a f:ℝ→ℝ)=ᵐ[μ]action μ a f:=applied_ae μ a f

lemma actual_action(a:ℝ)(f:Hilbert μ)(x:ℝ):
    action μ a f x=∫y,kernel a x y*f y ∂μ:=by
  rw [action,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [row_ae μ a x] with y Y
  change inner ℝ (row μ a x y) (f y)=kernel a x y*f y
  rw [Y,RCLike.inner_apply']
  rfl

lemma f_int(f:Hilbert μ):Integrable (fun y:ℝ=>f y) μ:=
  memLp_one_iff_integrable.1 ((Lp.memLp f).mono_exponent (by norm_num))

lemma action_integrable(a x:ℝ)(f:Hilbert μ):
    Integrable (fun y=>kernel a x y*f y) μ:=by
  apply (f_int μ f).norm.mono' ((kernel_cont a x).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  apply ae_of_all
  intro y
  change ‖kernel a x y*f y‖≤‖f y‖
  rw [norm_mul,Real.norm_of_nonneg (kernel_pos a x y).le]
  simpa using mul_le_mul_of_nonneg_right (kernel_le a x y) (norm_nonneg (f y))

#print axioms operator_norm
#print axioms actual_action
end AdS5CFT4.Localization.LadderBirman
