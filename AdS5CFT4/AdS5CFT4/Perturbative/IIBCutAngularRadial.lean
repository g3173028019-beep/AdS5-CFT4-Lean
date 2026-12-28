import AdS5CFT4.Perturbative.IIBCutAngularBase

/-! For the actual ten-dimensional cut, disintegrate the eight
spectator Cartesian momentum coordinates, producing ρ⁷dρ. Then
the true two-dimensional polar coordinate chart contributes one further
power of r. All integrals are nonnegative, admitting collinear kernels. -/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Filter Metric
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open scoped ENNReal

def area7:ℝ≥0∞:=((volume:Measure E8).toSphere) univ
theorem area7_finite:area7≠⊤:=measure_ne_top _ _
theorem area7_nonzero:area7≠0:=by
  unfold area7
  intro eq
  have e:((volume:Measure E8).toSphere)=0:=Measure.measure_univ_eq_zero.mp eq
  exact Measure.toSphere_ne_zero (volume:Measure E8) e

theorem radial8_lintegral(f:ℝ→ℝ≥0∞)(fm:Measurable f):
    (∫⁻x:E8,f ‖x‖)=area7*(∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (r^7)*f r):=by
  let e:=homeomorphUnitSphereProd E8
  have E:(∫⁻r:Ioi (0:ℝ),f r.val ∂Measure.volumeIoiPow 7)=
      ∫⁻r in Ioi (0:ℝ),ENNReal.ofReal (r^7)*f r:=by
    rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _
      (f:=fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.val^7))
      ((measurable_subtype_coe.pow_const 7).ennreal_ofReal) (g:=fun r:Ioi (0:ℝ)=>f r.val)
      (fm.comp measurable_subtype_coe)]
    exact lintegral_subtype_comap (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun r:ℝ=>ENNReal.ofReal (r^7)*f r)
  calc
    _=∫⁻x:({0}ᶜ:Set E8),f ‖x.val‖ ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x:E8=>f ‖x‖),restrict_compl_singleton]
    _=∫⁻p,f (p.2.val) ∂((volume:Measure E8).toSphere).prod (Measure.volumeIoiPow 7):=by
      have L:=(volume:Measure E8).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        e.measurableEmbedding (fun p=>f p.2.val)
      simpa [e,homeomorphUnitSphereProd_apply_snd_coe,E8] using L
    _=_:=by
      rw [←E]
      conv_lhs=>arg 2;ext p;rw [←one_mul (f p.2.val)]
      rw [lintegral_prod_mul (f:=fun _:sphere (0:E8) 1=>1) (g:=fun r:Ioi (0:ℝ)=>f r.val) measurable_const.aemeasurable (fm.comp measurable_subtype_coe).aemeasurable,
          lintegral_const,one_mul,area7]

def flatKernel(f:ℝ→ℝ≥0∞)(x ρ:ℝ):ℝ≥0∞:=
    if Real.sqrt (x^2+ρ^2)<1 then f (x/Real.sqrt (x^2+ρ^2)) else 0
def radialKernel(f:ℝ→ℝ≥0∞)(p:ℝ×ℝ):ℝ≥0∞:=
    if 0<p.2 then ENNReal.ofReal (p.2^7)*flatKernel f p.1 p.2 else 0

theorem flatKernel_meas {f:ℝ→ℝ≥0∞}(fm:Measurable f):
    Measurable (Function.uncurry (flatKernel f)):=by
  have C:Continuous (fun z:ℝ×ℝ=>Real.sqrt (z.1^2+z.2^2)):=by fun_prop
  have M:Measurable (fun z:ℝ×ℝ=>z.1/Real.sqrt (z.1^2+z.2^2)):=
    measurable_fst.div C.measurable
  exact (fm.comp M).piecewise (measurableSet_lt C.measurable measurable_const) measurable_const

theorem radialKernel_meas {f:ℝ→ℝ≥0∞}(fm:Measurable f):
    Measurable (radialKernel f):=by
  have M:Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal (p.2^7)*flatKernel f p.1 p.2):=
    ((measurable_snd.pow_const 7).ennreal_ofReal).mul (flatKernel_meas fm)
  exact M.piecewise (measurableSet_lt (f:=fun _:ℝ×ℝ=>0) measurable_const measurable_snd) measurable_const

theorem direction_ball_to_plane(f:ℝ→ℝ≥0∞)(fm:Measurable f):
    (∫⁻x:Ambient9,dirBall (innerSL ℝ e0) f x)=area7*(∫⁻p:ℝ×ℝ,radialKernel f p):=by
  rw [←flatSplit_preserving.lintegral_comp_emb flatSplit.measurableEmbedding]
  have P(p:ℝ×E8):dirBall (innerSL ℝ e0) f (flatSplit p)=flatKernel f p.1 ‖p.2‖:=by
    obtain ⟨x,v⟩:=p
    unfold dirBall flatKernel
    rw [flatSplit_norm]
    have J:(innerSL ℝ e0) (flatSplit (x,v))=x:=by
      simp [e0,EuclideanSpace.inner_single_left,flatSplit_zero]
    rw [J]
  simp_rw [P]
  have mk:Measurable (fun z:ℝ×E8=>flatKernel f z.1 ‖z.2‖):=
    (flatKernel_meas fm).comp (measurable_fst.prodMk (continuous_norm.measurable.comp measurable_snd))
  change (∫⁻p:ℝ×E8,flatKernel f p.1 ‖p.2‖ ∂(volume:Measure ℝ).prod (volume:Measure E8))=
    area7*(∫⁻p:ℝ×ℝ,radialKernel f p ∂(volume:Measure ℝ).prod (volume:Measure ℝ))
  rw [lintegral_prod _ mk.aemeasurable]
  have rx(x:ℝ):
      (∫⁻v:E8,flatKernel f x ‖v‖)=area7*(∫⁻ρ:ℝ,radialKernel f (x,ρ)):=by
    rw [radial8_lintegral (flatKernel f x) ((flatKernel_meas fm).comp (measurable_const.prodMk measurable_id))]
    congr 1
    rw [←lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro ρ
    by_cases h:0<ρ <;>simp [radialKernel,h]
  simp_rw [rx]
  rw [lintegral_const_mul' _ _ area7_finite,←lintegral_prod _ (radialKernel_meas fm).aemeasurable]

#print axioms radial8_lintegral
#print axioms direction_ball_to_plane
end AdS5CFT4.Perturbative.IIBCut
