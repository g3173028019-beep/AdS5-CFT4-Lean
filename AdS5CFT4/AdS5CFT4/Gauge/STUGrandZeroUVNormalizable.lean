import AdS5CFT4.Gauge.STUGrandZeroUVGauge
/-! Actual improved falloff of the exterior metric perturbation
in the asymptotically corrected radial chart. Finite u^4 coefficient
limits follow from true scalar differentiation at y=u²=0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero.UVGauge
open Real Set Filter
open scoped Topology
theorem lq_diff(K:ℝ)(x:Charge):DifferentiableAt ℝ (lq K x) 0:=by
  unfold lq
  exact ((((differentiableAt_const _).div (Hy_jet K x 0 0).differentiableAt (show Hy K x 0 0≠0 by simp)).add
    ((differentiableAt_const _).div (Hy_jet K x 1 0).differentiableAt (show Hy K x 1 0≠0 by simp))).add
    ((differentiableAt_const _).div (Hy_jet K x 2 0).differentiableAt (show Hy K x 2 0≠0 by simp)))
theorem ld_diff(K:ℝ)(x z:Charge):DifferentiableAt ℝ (ld K x z) 0:=by
  unfold ld
  exact ((((differentiableAt_const _).div (Hy_jet K x 0 0).differentiableAt (show Hy K x 0 0≠0 by simp)).add
    ((differentiableAt_const _).div (Hy_jet K x 1 0).differentiableAt (show Hy K x 1 0≠0 by simp))).add
    ((differentiableAt_const _).div (Hy_jet K x 2 0).differentiableAt (show Hy K x 2 0≠0 by simp)))
theorem Dy_diff(K:ℝ)(x:Charge):DifferentiableAt ℝ (Dy K x) 0:=by
  unfold Dy
  exact (Py_jet K x (y:=0) le_rfl).differentiableAt.sub
    (((hasDerivAt_pow 2 (0:ℝ)).const_mul (M K)).differentiableAt)
theorem Ey_diff(K:ℝ)(x:Charge):DifferentiableAt ℝ (Ey K x) 0:=by
  unfold Ey
  exact ((((logPy_jet K x (y:=0) le_rfl).const_mul (-2)).div_const 3).exp).differentiableAt
theorem Xdy_diff(K:ℝ)(x:Charge):DifferentiableAt ℝ (Xdy K x) 0:=
  (((Xy_jet K x (y:=0) le_rfl).differentiableAt.mul (lq_diff K x)).div_const 3)
theorem Fdy_diff(K:ℝ)(x:Charge):DifferentiableAt ℝ (Fdy K x) 0:=by
  unfold Fdy
  exact (Ey_diff K x).mul
    ((((Py_jet K x (y:=0) le_rfl).differentiableAt.mul (lq_diff K x)).sub
      ((hasDerivAt_id' (0:ℝ)).const_mul (2*M K)).differentiableAt).sub
      ((((Dy_diff K x).const_mul 2).mul (lq_diff K x)).div_const 3))
theorem SX_diff(K:ℝ)(x z:Charge):DifferentiableAt ℝ (SX K x z) 0:=by
  have X:=(Xy_jet K x (y:=0) le_rfl).differentiableAt
  unfold SX
  exact (((X.mul (ld_diff K x z)).div_const 3).add
    ((((differentiableAt_id.mul (Xdy_diff K x)).sub X)).const_mul (sumDot K x z/3)))
theorem SF_diff(K:ℝ)(x z:Charge):DifferentiableAt ℝ (SF K x z) 0:=by
  have F:=(Fy_jet K x (y:=0) le_rfl).differentiableAt
  unfold SF
  exact ((((Ey_diff K x).mul ((Py_jet K x (y:=0) le_rfl).differentiableAt.sub
    (((Dy_diff K x).const_mul 2).div_const 3))).mul (ld_diff K x z)).add
    (((differentiableAt_id.mul (Fdy_diff K x)).sub F).const_mul (sumDot K x z/3)))
theorem actual_divided {f:ℝ→ℝ}(f0:f 0=0)(D:DifferentiableAt ℝ f 0):
    Tendsto (fun u:ℝ=>f (u^2)/u^2) (𝓝[>] 0) (𝓝 (deriv f 0)):=by
  have H: Tendsto (fun u:ℝ=>u^2) (𝓝[>] 0) (𝓝[≠] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have C:Continuous (fun u:ℝ=>u^2):=by fun_prop
      simpa using C.continuousAt (x:=(0:ℝ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact pow_ne_zero _ (show 0<u from hu).ne'
  have E:=D.hasDerivAt.tendsto_slope.comp H
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp [slope_def_field,f0]
theorem actual_X_normalizable(K:ℝ)(x z:Charge):
    Tendsto (fun u=> (deriv (fun t=>Xuv K u (path x z t)) 0+
      u^2*(ξ K x z u*deriv (fun s=>Xuv K s x/s^2) u))/u^4)
      (𝓝[>] 0) (𝓝 (deriv (SX K x z) 0)):=by
  apply (actual_divided (SX_zero K x z) (SX_diff K x z)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [actual_X_cancel K x z (show 0<u from hu)]
  field_simp [show u≠0 from (show 0<u from hu).ne'] <;>ring
theorem actual_F_normalizable(K:ℝ)(x z:Charge):
    Tendsto (fun u=> (deriv (fun t=>Fuv K u (path x z t)) 0+
      u^2*(ξ K x z u*deriv (fun s=>Fuv K s x/s^2) u))/u^4)
      (𝓝[>] 0) (𝓝 (deriv (SF K x z) 0)):=by
  apply (actual_divided (SF_zero K x z) (SF_diff K x z)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [actual_F_cancel K x z (show 0<u from hu)]
  field_simp [show u≠0 from (show 0<u from hu).ne'] <;>ring
#print axioms actual_X_normalizable
#print axioms actual_F_normalizable
end AdS5CFT4.Gauge.STUGrandZero.UVGauge
