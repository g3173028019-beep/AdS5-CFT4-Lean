import AdS5CFT4.Perturbative.BESCuspCouplingHilbertJet

/-! Genuine all-real-g Hilbert sensitivity of the unique BES solution.
The real linear response is the solution of its original operator
with the independently differentiated frozen source. Uniform
inverse bound and strong parameter continuity suffice. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

def stateResponse(g:ℝ):H:=Classical.choose (actual_H_solution g (frozenJetH g (physicalQuotient g))).exists

theorem stateResponse_eq(g:ℝ):stateResponse g+(4*g^2)•HOp (fullKernel g) (stateResponse g)=
    frozenJetH g (physicalQuotient g):=
  Classical.choose_spec (actual_H_solution g (frozenJetH g (physicalQuotient g))).exists

def stateSlope(g h:ℝ):H:=h⁻¹•(physicalH (g+h)-physicalH g)

theorem frozenH_self(g:ℝ):frozenH g (physicalQuotient g)=physicalH g:=by
  unfold frozenH
  rw [←physicalH_eq g]
  change physicalH g+(4*g^2)•HOp (fullKernel g) (physicalH g)-(4*g^2)•HOp (fullKernel g) (physicalH g)=_
  abel

theorem actual_state_slope_equation(g h:ℝ):
    stateSlope g h+(4*(g+h)^2)•HOp (fullKernel (g+h)) (stateSlope g h)
      =frozenSlopeH g h (physicalQuotient g):=by
  let a:=g+h
  let K:=HOp (fullKernel a)
  let c:=4*a^2
  have E:physicalH a+c•K (physicalH a)=weightedForcing a:=physicalH_eq a
  unfold stateSlope frozenSlopeH
  rw [frozenH_self]
  change h⁻¹•(physicalH a-physicalH g)+c•K (h⁻¹•(physicalH a-physicalH g))=
    h⁻¹•(frozenH a (physicalQuotient g)-physicalH g)
  rw [map_smul,map_sub,smul_comm c h⁻¹,←smul_add]
  congr 1
  unfold frozenH
  change physicalH a-physicalH g+c•(K (physicalH a)-K (physicalH g))=
    weightedForcing a-c•K (physicalH g)-physicalH g
  rw [←E,smul_sub]
  abel

theorem stateResponse_operator_limit(g:ℝ):
    Tendsto (fun h:ℝ=>stateResponse g+(4*(g+h)^2)•HOp (fullKernel (g+h)) (stateResponse g))
      (𝓝[≠] 0) (𝓝 (frozenJetH g (physicalQuotient g))):=by
  have A:Tendsto (fun h:ℝ=>g+h) (𝓝[≠] 0) (𝓝 g):=by
    have T:Tendsto (fun h:ℝ=>h) (𝓝[≠] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using T.const_add g
  have B:Continuous (fun a:ℝ=>4*a^2):=by fun_prop
  have C:Tendsto (fun a:ℝ=>4*a^2) (𝓝 g) (𝓝 (4*g^2)):=B.continuousAt.tendsto
  have K:Tendsto (fun _ :ℝ=>stateResponse g) (𝓝[≠] 0) (𝓝 (stateResponse g)):=tendsto_const_nhds
  have T:=K.add ((C.comp A).smul ((full_hilbert_param g (stateResponse g)).comp A))
  rw [stateResponse_eq g] at T
  exact T

theorem actual_BES_H_jet(g:ℝ):HasDerivAt physicalH (stateResponse g) g:=by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  change Tendsto (fun h=>stateSlope g h) (𝓝[≠] 0) (𝓝 (stateResponse g))
  have T:=(actual_frozen_H_jet g (physicalQuotient g)).tendsto_slope_zero
  change Tendsto (fun h=>frozenSlopeH g h (physicalQuotient g)) (𝓝[≠] 0) (𝓝 (frozenJetH g (physicalQuotient g))) at T
  have D:=T.sub (stateResponse_operator_limit g)
  rw [sub_self] at D
  have U:=D.norm.const_mul 2
  rw [norm_zero,mul_zero] at U
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ U
  apply Eventually.of_forall
  intro h
  have E:=full_resolvent_bound (g+h) (stateSlope g h-stateResponse g)
  rw [map_sub,smul_sub,show stateSlope g h-stateResponse g+
      ((4*(g+h)^2) • HOp (fullKernel (g+h)) (stateSlope g h)-
        (4*(g+h)^2) • HOp (fullKernel (g+h)) (stateResponse g))=
      (stateSlope g h+(4*(g+h)^2)•HOp (fullKernel (g+h)) (stateSlope g h))-
      (stateResponse g+(4*(g+h)^2)•HOp (fullKernel (g+h)) (stateResponse g)) by abel] at E
  rwa [actual_state_slope_equation] at E

#print axioms actual_BES_H_jet
end AdS5CFT4.Perturbative.BES.Cusp
