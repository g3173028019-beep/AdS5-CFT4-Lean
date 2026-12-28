import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.UniformSpace.Cauchy
/-! A genuine finite endpoint for any differentiated radial
quantity with O(t^{-1/2}) derivative. In the square-root
coordinate its derivative is bounded, giving both an actual
Cauchy limit and the quantitative O(√t) error. -/
noncomputable section
namespace AdS5CFT4.Gauge.UVLimit
open Real Set Filter
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem sqrt_domain{δ x:ℝ}(dp:0<δ)(H:x∈Ioo 0 δ):sqrt x∈Ioo 0 (sqrt δ):=
  ⟨sqrt_pos.mpr H.1,sqrt_lt_sqrt H.1.le H.2⟩
theorem sqrt_inverse_domain{δ x:ℝ}(dp:0<δ)(H:x∈Ioo 0 (sqrt δ)):x^2∈Ioo 0 δ:=by
  refine ⟨sq_pos_of_pos H.1,?_⟩
  nlinarith [sq_sqrt dp.le,sqrt_nonneg δ,H.1,H.2]
theorem sqrt_derivative_distance{f df:ℝ→E}{δ C:ℝ}(dp:0<δ)(cp:0≤C)
    (J:∀t∈Ioo 0 δ,HasDerivAt f (df t) t)(B:∀t∈Ioo 0 δ,‖df t‖≤C/sqrt t)
    {x y:ℝ}(X:x∈Ioo 0 δ)(Y:y∈Ioo 0 δ):
    ‖f x-f y‖≤2*C*|sqrt x-sqrt y|:=by
  let F:=fun t:ℝ=>f (t^2)
  let D:=fun t:ℝ=>(2*t) • df (t^2)
  have H(t:ℝ)(ht:t∈Ioo 0 (sqrt δ)):HasDerivAt F (D t) t:=by
    have T:=(J (t^2) (sqrt_inverse_domain dp ht)).scomp t (hasDerivAt_pow 2 t)
    simpa [F,D,Function.comp_def] using T
  have DB(t:ℝ)(ht:t∈Ioo 0 (sqrt δ)):‖D t‖≤2*C:=by
    have T:=B (t^2) (sqrt_inverse_domain dp ht)
    rw [sqrt_sq_eq_abs,abs_of_pos ht.1] at T
    unfold D
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) ht.1.le)]
    exact (mul_le_mul_of_nonneg_left T (mul_nonneg (by norm_num) ht.1.le)).trans_eq (by field_simp [ht.1.ne'])
  have S:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(H t ht).hasDerivWithinAt) DB (convex_Ioo 0 (sqrt δ)) (sqrt_domain dp Y) (sqrt_domain dp X)
  simpa [F,sq_sqrt X.1.le,sq_sqrt Y.1.le,Real.norm_eq_abs] using S
theorem derivative_endpoint{f df:ℝ→E}{δ C:ℝ}(dp:0<δ)(cp:0≤C)
    (J:∀t∈Ioo 0 δ,HasDerivAt f (df t) t)(B:∀t∈Ioo 0 δ,‖df t‖≤C/sqrt t):
    ∃L:E,Tendsto f (𝓝[>] (0:ℝ)) (𝓝 L)∧∀x∈Ioo 0 δ,‖f x-L‖≤2*C*sqrt x:=by
  have D(x y:ℝ)(X:x∈Ioo 0 δ)(Y:y∈Ioo 0 δ):‖f x-f y‖≤2*C*|sqrt x-sqrt y|:=
    sqrt_derivative_distance dp cp J B X Y
  have K:Cauchy (Filter.map f (𝓝[>] (0:ℝ))) := by
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance,?_⟩
    intro ε ep
    let r:=ε/(8*(C+1))
    have rp:0<r:=by unfold r;positivity
    let d:=min δ (r^2)
    have d0:0<d:=lt_min dp (sq_pos_of_pos rp)
    refine ⟨f '' Ioo 0 d,Filter.mem_map.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT d0) ?_),?_⟩
    · intro x X;exact ⟨x,X,rfl⟩
    · rintro _ ⟨x,X,rfl⟩ _ ⟨y,Y,rfl⟩
      rw [dist_eq_norm]
      have X0:x∈Ioo 0 δ:=⟨X.1,X.2.trans_le (min_le_left ..)⟩
      have Y0:y∈Ioo 0 δ:=⟨Y.1,Y.2.trans_le (min_le_left ..)⟩
      have U:sqrt x<r:=by
        have T:=sqrt_lt_sqrt X.1.le (X.2.trans_le (min_le_right ..))
        simpa [sqrt_sq_eq_abs,abs_of_pos rp] using T
      have V:sqrt y<r:=by
        have T:=sqrt_lt_sqrt Y.1.le (Y.2.trans_le (min_le_right ..))
        simpa [sqrt_sq_eq_abs,abs_of_pos rp] using T
      have F:|sqrt x-sqrt y|≤2*r:=abs_le.mpr ⟨by linarith [sqrt_nonneg x],by linarith [sqrt_nonneg y]⟩
      have Q:2*C*(2*r)<ε:=by
        have T:r*(8*(C+1))=ε:=by unfold r;field_simp [show 8*(C+1)≠0 by positivity]
        nlinarith [mul_nonneg cp rp.le]
      exact (D x y X0 Y0).trans_lt ((mul_le_mul_of_nonneg_left F (by positivity)).trans_lt Q)
  obtain ⟨L,LT⟩:=cauchy_map_iff_exists_tendsto.mp K
  refine ⟨L,LT,?_⟩
  intro x X
  have V:Tendsto (fun y=>‖f x-f y‖) (𝓝[>] (0:ℝ)) (𝓝 ‖f x-L‖):=
    (tendsto_const_nhds.sub LT).norm
  have S:Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have T:ContinuousWithinAt Real.sqrt (Ioi (0:ℝ)) 0:=continuous_sqrt.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt,sqrt_zero] using T
  have T:Tendsto (fun y=>2*C*|sqrt x-sqrt y|) (𝓝[>] (0:ℝ)) (𝓝 (2*C*sqrt x)):=by
    have U:Tendsto (fun y=>sqrt x-sqrt y) (𝓝[>] (0:ℝ)) (𝓝 (sqrt x)):=by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=sqrt x)).sub S
    simpa only [abs_of_nonneg (sqrt_nonneg x)] using (tendsto_const_nhds (x:=2*C)).mul U.abs
  exact le_of_tendsto_of_tendsto V T (by
    filter_upwards [Ioo_mem_nhdsGT dp] with y Y
    exact D x y X Y)
#print axioms derivative_endpoint
end AdS5CFT4.Gauge.UVLimit
