import AdS5CFT4.Perturbative.BESCuspCouplingStateJet

/-! True pointwise coupling slope of the original bounded physical
BES density. The differentiable moving Hilbert solution is used in
the integral representative, not evaluated at a point as an L² class. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

def quotientResponse(g t:ℝ):ℝ:=frozenJet g (physicalQuotient g) t-
  4*g^2*Happly (fullKernel g) (stateResponse g) t

theorem true_quotient_slope(g h t:ℝ):
    h⁻¹*(physicalQuotient (g+h) t-physicalQuotient g t)=
      frozenSlope g h (physicalQuotient g) t-4*(g+h)^2*Happly (fullKernel (g+h)) (stateSlope g h) t:=by
  let a:=g+h
  have E:physicalQuotient g t=frozenSource g (physicalQuotient g) t:=by
    rw [quotient_actual]
    rfl
  have D:physicalQuotient a t=Kfull a t 0-4*a^2*Happly (fullKernel a) (physicalH a) t:=quotient_actual a t
  unfold frozenSlope frozenSource stateSlope fixedApply
  rw [show Happly (fullKernel a) (h⁻¹•(physicalH a-physicalH g)) t=
      h⁻¹*(Happly (fullKernel a) (physicalH a) t-Happly (fullKernel a) (physicalH g) t) by
      have T:=congrArg (fun b:B=>b t) ((HtoBOp (fullKernel a)).map_smul h⁻¹ (physicalH a-physicalH g))
      change Happly (fullKernel a) (h⁻¹•(physicalH a-physicalH g)) t=
        h⁻¹*Happly (fullKernel a) (physicalH a-physicalH g) t at T
      exact T.trans (by rw [Happly_sub])]
  change h⁻¹*(physicalQuotient a t-physicalQuotient g t)=
    h⁻¹*(Kfull a t 0-4*a^2*Happly (fullKernel a) (physicalH g) t-
      (Kfull g t 0-4*g^2*Happly (fullKernel g) (physicalH g) t))-
    4*a^2*(h⁻¹*(Happly (fullKernel a) (physicalH a) t-Happly (fullKernel a) (physicalH g) t))
  rw [D,quotient_actual g t]
  ring

theorem moving_response_apply(g t:ℝ):
    Tendsto (fun h=>Happly (fullKernel (g+h)) (stateSlope g h) t) (𝓝[≠] 0)
      (𝓝 (Happly (fullKernel g) (stateResponse g) t)):=by
  have A:Tendsto (fun h:ℝ=>g+h) (𝓝[≠] 0) (𝓝 g):=by
    have T:Tendsto (fun h:ℝ=>h) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using T.const_add g
  have S: Tendsto (fun h=>stateSlope g h) (𝓝[≠] 0) (𝓝 (stateResponse g)):=(actual_BES_H_jet g).tendsto_slope_zero
  have P:∀ᶠ h in 𝓝[≠] 0,(fullKernel (g+h)).cap≤localCap g:=A (localCap_eventually g)
  have C:Tendsto (fun h=>Happly (fullKernel (g+h)) (stateResponse g) t) (𝓝[≠] 0)
      (𝓝 (Happly (fullKernel g) (stateResponse g) t)):=
    (Happly_param fullKernel g (localCap g) (stateResponse g)
      (fun x y=>(Kfull_param x y).continuousAt.tendsto) (localCap_eventually g) t).comp A
  have N:Tendsto (fun h=>localCap g*massHalf*‖stateSlope g h-stateResponse g‖) (𝓝[≠] 0) (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp S).const_mul (localCap g*massHalf)
  have E:Tendsto (fun h=>Happly (fullKernel (g+h)) (stateSlope g h) t-
        Happly (fullKernel (g+h)) (stateResponse g) t) (𝓝[≠] 0) (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ N
    filter_upwards [P] with h H
    rw [←Happly_sub]
    exact (Happly_bound _ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H massHalf_nonneg) (norm_nonneg _))
  have T:=E.add C
  rw [zero_add] at T
  exact T.congr (fun _=>by ring)

theorem actual_quotient_g_jet(g t:ℝ):
    HasDerivAt (fun a=>physicalQuotient a t) (quotientResponse g t) g:=by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have A:Tendsto (fun h:ℝ=>4*(g+h)^2) (𝓝[≠] 0) (𝓝 (4*g^2)):=by
    have T:Continuous (fun h:ℝ=>4*(g+h)^2):=by fun_prop
    simpa only [add_zero] using (T.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have J:=(frozenSlope_pointwise g (physicalQuotient g) t).sub (A.mul (moving_response_apply g t))
  exact J.congr (fun h=>(true_quotient_slope g h t).symm)

theorem actual_cusp_g_jet(g:ℝ):
    HasDerivAt cusp (32*g*physicalQuotient g 0+16*g^2*quotientResponse g 0) g:=by
  have J:HasDerivAt (fun a:ℝ=>16*a^2) (32*g) g:=by
    convert ((hasDerivAt_id' g).pow 2).const_mul 16 using 1 <;>ring
  exact J.mul (actual_quotient_g_jet g 0)

#print axioms actual_quotient_g_jet
#print axioms actual_cusp_g_jet
end AdS5CFT4.Perturbative.BES.Cusp
