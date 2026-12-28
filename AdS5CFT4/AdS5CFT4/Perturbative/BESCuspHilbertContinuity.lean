import AdS5CFT4.Perturbative.BESCuspAllCouplingBound
/-! Actual finite-measure L² dominated-convergence bridge for the
parameter-dependent bounded representatives of the BES integral
operators. We prove strong continuity using genuine Hilbert norm
squares rather than an unproved operator-norm continuity assertion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped InnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false
theorem H_representative_square(F G:H)(f h:ℝ→ℝ)
    (P:F=ᵐ[thermalMeasure] f)(Q:G=ᵐ[thermalMeasure] h):
    ‖F-G‖^2=∫t,(f t-h t)^2 ∂thermalMeasure:=by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F G,P,Q] with t T E D
  rw [T]
  simp only [Pi.sub_apply,Real.inner_apply,E,D]
  ring
theorem reps_tendsto(F:ℝ→H)(f:ℝ→ℝ→ℝ)(g:ℝ)(C:ℝ)(C0:0≤C)
    (R:∀a,F a=ᵐ[thermalMeasure] f a)(Cts:∀a,Continuous (f a))
    (T:∀t,Tendsto (fun a=>f a t) (𝓝 g) (𝓝 (f g t)))
    (P:∀ᶠ a in 𝓝 g,∀t,|f a t|≤C)(Q:∀t,|f g t|≤C):
    Tendsto F (𝓝 g) (𝓝 (F g)):=by
  have E:Tendsto (fun a=>∫t,(f a t-f g t)^2 ∂thermalMeasure) (𝓝 g) (𝓝 0):=by
    have D:=tendsto_integral_filter_of_dominated_convergence (μ:=thermalMeasure)
      (F:=fun a t=>(f a t-f g t)^2) (f:=fun _:ℝ=>(0:ℝ)) (bound:=fun _:ℝ=>(2*C)^2)
      (Eventually.of_forall (fun a=>((((Cts a).sub (Cts g)).pow 2).aestronglyMeasurable)))
      (show ∀ᶠ a in 𝓝 g,∀ᵐ t ∂thermalMeasure,‖(f a t-f g t)^2‖≤(2*C)^2 from by
        filter_upwards [P] with a A
        apply ae_of_all _
        intro t
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (f a t-f g t)]
        have M:|f a t-f g t|≤2*C:=(show |f a t-f g t|≤|f a t|+|f g t| by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (f a t) (-f g t)).trans (by linarith [A t,Q t])
        exact pow_le_pow_left₀ (abs_nonneg _) M _)
      (integrable_const _)
      (ae_of_all _ (fun t=>by simpa only [sub_self,zero_pow (by decide:2≠(0:ℕ))] using ((T t).sub_const (f g t)).pow 2))
    simpa only [integral_zero] using D
  have S:Tendsto (fun a=>‖F a-F g‖^2) (𝓝 g) (𝓝 0):=by
    apply E.congr'
    exact Eventually.of_forall (fun a=>(H_representative_square (F a) (F g) (f a) (f g) (R a) (R g)).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have J:= (Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp S
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using J
theorem Happly_param(k:ℝ→Kernel)(g:ℝ)(C:ℝ)(f:H)
    (P:∀t s,Tendsto (fun a=>(k a).run t s) (𝓝 g) (𝓝 ((k g).run t s)))
    (Q:∀ᶠ a in 𝓝 g,(k a).cap≤C)(t:ℝ):
    Tendsto (fun a=>Happly (k a) f t) (𝓝 g) (𝓝 (Happly (k g) f t)):=by
  unfold Happly
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun s=>C*‖f s‖)
  · exact Eventually.of_forall (fun a=>(Happly_L1 (k a) f t).aestronglyMeasurable)
  · filter_upwards [Q] with a E
    apply ae_of_all _
    intro s
    rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs (f s)]
    exact mul_le_mul_of_nonneg_right (((k a).bound t s).trans E) (norm_nonneg _)
  · exact (H_L1 f).norm.const_mul _
  · exact ae_of_all _ (fun s=>(P t s).mul_const (f s))
theorem HOp_param(k:ℝ→Kernel)(g:ℝ)(C:ℝ)(f:H)(C0:0≤C)
    (P:∀t s,Tendsto (fun a=>(k a).run t s) (𝓝 g) (𝓝 ((k g).run t s)))
    (Q:∀ᶠ a in 𝓝 g,(k a).cap≤C)(R:(k g).cap≤C):
    Tendsto (fun a=>HOp (k a) f) (𝓝 g) (𝓝 (HOp (k g) f)):=by
  refine reps_tendsto (fun a=>HOp (k a) f) (fun a t=>Happly (k a) f t) g (C*massHalf*‖f‖)
    (by positivity [massHalf_nonneg]) (fun a=>HOp_ae _ _) (fun a=>Happly_cont _ _) (Happly_param k g C f P Q) ?_ ?_
  · filter_upwards [Q] with a A t
    apply (Happly_bound _ _ _).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A massHalf_nonneg) (norm_nonneg _)
  · intro t
    apply (Happly_bound _ _ _).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right R massHalf_nonneg) (norm_nonneg _)
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.HOp_param
