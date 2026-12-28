import AdS5CFT4.Moduli.D3JostIntegrand

/-! Legitimate first and second differentiation of the radial Jost
integral, using an integrable bound throughout a real neighborhood of
each radius and keeping the same branch for positive and negative
half powers. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Jost
open Complex Real Set Filter MeasureTheory
open scoped Topology
theorem J_derivative {x q:ℝ}(hx:0<x)(hq:0≤q)(q2:q≤2):
    HasDerivAt (J q) ((2*(q:ℂ))*J (q-1) x) x :=by
  let U:=Ioo (x/2) (2*x)
  have hu:U∈𝓝 x:=Ioo_mem_nhds (by linarith) (by linarith)
  have qs:-1≤q-1:=by linarith
  have qt:q-1≤2:=by linarith
  have meas:∀ᶠ y in 𝓝 x,AEStronglyMeasurable (factor q y)
        (volume.restrict (Ioi (0:ℝ))):=by
    filter_upwards [hu] with y hy
    exact (factor_ct q y (by change x/2<y ∧ y<2*x at hy;linarith [hy.1])).aestronglyMeasurable measurableSet_Ioi
  let F' (y t:ℝ):ℂ:=(2*(q:ℂ))*factor (q-1) y t
  have hme:AEStronglyMeasurable (F' x) (volume.restrict (Ioi (0:ℝ))):=
    (factor_ct (q-1) x hx).aestronglyMeasurable measurableSet_Ioi |>.const_mul _
  have normb:∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),∀y∈U,‖F' y t‖≤‖2*(q:ℂ)‖*dom x t:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    intro y hy
    dsimp [F'];rw [norm_mul];exact mul_le_mul_of_nonneg_left (factor_bound hx hy.1 hy.2 ht qs qt) (norm_nonneg _)
  have diff:∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),∀y∈U,HasDerivAt (fun s↦factor q s t) (F' y t) y:=by
    apply Eventually.of_forall;intro t y hy;exact factor_d q y t (by linarith [hy.1])
  have whole:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun y t↦factor q y t) hu meas
    (factor_integrable hx (by linarith) q2) hme normb ((dom_integrable x).const_mul _) diff
  unfold J; simpa only [F',integral_const_mul] using whole.2

theorem characteristic_jets {x:ℝ}(hx:0<x):
    HasDerivAt (J p) (3*J (1/2) x) x ∧
    HasDerivAt (J (1/2)) (J (-(1/2)) x) x :=by
  constructor
  · have h:=J_derivative (q:=p) hx (by norm_num[p]) (by norm_num[p])
    norm_num [p] at h ⊢;exact h
  · have h:=J_derivative (q:=1/2) hx (by norm_num) (by norm_num)
    norm_num at h ⊢;exact h

#print axioms characteristic_jets
end AdS5CFT4.Moduli.Absorb.Jost
