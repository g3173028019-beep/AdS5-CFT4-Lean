import AdS5CFT4.Gauge.FluidShockClock
/-! True heteroclinic profile for any positive continuous
mobility in a finite interval, using a globally invertible
integral clock and actual inverse differentiation. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real Filter Set
open scoped Topology
theorem exact_heteroclinic {a b:ℝ}(hab:a<b){M:ℝ→ℝ}(cont:ContinuousOn M (Icc a b))
    (pos:∀v∈Icc a b,0<M v):
    ∃f:ℝ→ℝ,(∀x,f x∈Ioo a b ∧ HasDerivAt f (M (f x)*(f x-a)*(f x-b)) x) ∧
      Tendsto f atBot (𝓝 b) ∧ Tendsto f atTop (𝓝 a) ∧ StrictAnti f:=by
  obtain ⟨e,he⟩:=clock_iso hab cont pos
  let f:=fun x:ℝ=>vel a b (e.symm (-x))
  have J:∀x,HasDerivAt (fun t:ℝ=>e.symm t) ((b-a)*M (vel a b (e.symm x))) x:=by
    intro x
    have K:=clock_jet hab cont pos (e.symm x)
    have E:∀t,clock a b M (e.symm t)=t:=by intro t;rw [←he,e.apply_symm_apply]
    have I:=HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt K
      (kernel_pos hab pos (e.symm x)).ne' (Filter.Eventually.of_forall E)
    unfold clockKernel at I
    simpa [one_div] using I
  have F:∀x,HasDerivAt f (M (f x)*(f x-a)*(f x-b)) x:=by
    intro x
    have Y:HasDerivAt (fun t:ℝ=>e.symm (-t)) (-(b-a)*M (f x)) x:=by
      apply ((J (-x)).comp x ((hasDerivAt_id' x).neg)).congr_deriv
      simp only [f];ring
    apply ((vel_jet hab (e.symm (-x))).comp x Y).congr_deriv
    change (f x-a)*(b-f x)/(b-a)*(-(b-a)*M (f x))=_
    field_simp [(sub_pos.mpr hab).ne'] <;>ring
  refine ⟨f,fun x=>⟨vel_mem hab _,F x⟩,?_,?_,?_⟩
  · exact (vel_top a b).comp (e.symm.tendsto_atTop.comp tendsto_neg_atBot_atTop)
  · exact (vel_bot a b).comp (e.symm.tendsto_atBot.comp tendsto_neg_atTop_atBot)
  · apply strictAnti_of_deriv_neg
    intro x
    rw [(F x).deriv]
    have P:=vel_mem hab (e.symm (-x))
    have Q:0<M (f x):=pos _ (Ioo_subset_Icc_self P)
    exact mul_neg_of_pos_of_neg (mul_pos Q (sub_pos.mpr P.1)) (sub_neg.mpr P.2)
#print axioms exact_heteroclinic
end AdS5CFT4.Gauge.FluidShock
