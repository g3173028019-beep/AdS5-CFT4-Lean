import AdS5CFT4.Perturbative.IIBCutShellChart
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Actual angular disintegration for the ten-dimensional cut's
eight-sphere rather than the internal D3 five-sphere. The real sphere
measure is the previously verified Moduli.LocalizedSphere8 measure.
We reuse the structure of the S⁵ Lebesgue polar proof with its new
nine spatial and eight spectator directions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Filter Metric
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open scoped ENNReal

def dirBall(ℓ:Ambient9 →L[ℝ] ℝ)(f:ℝ→ℝ≥0∞)(x:Ambient9):ℝ≥0∞:=
    if ‖x‖<1 then f (ℓ x/‖x‖) else 0

theorem dirBall_meas (ℓ:Ambient9 →L[ℝ] ℝ){f:ℝ→ℝ≥0∞}(fm:Measurable f):
    Measurable (dirBall ℓ f):=by
  unfold dirBall
  exact (fm.comp (ℓ.continuous.measurable.div continuous_norm.measurable)).piecewise
    (measurableSet_lt continuous_norm.measurable measurable_const) measurable_const

private def radialCut(r:Ioi (0:ℝ)):ℝ≥0∞:=if r.val<1 then 1 else 0
private theorem radialCut_meas:Measurable radialCut:=by
  unfold radialCut
  exact measurable_const.piecewise (measurableSet_lt measurable_subtype_coe measurable_const) measurable_const
private theorem radialCut_mass:
    (∫⁻r:Ioi (0:ℝ),radialCut r ∂Measure.volumeIoiPow 8)=ENNReal.ofReal (1/9):=by
  have P:radialCut=(Iio (⟨1,by norm_num⟩:Ioi (0:ℝ))).indicator (fun _=>1):=by
    ext r
    by_cases h:r.val<1 <;> simp [radialCut,h,show (r < (⟨1,by norm_num⟩:Ioi (0:ℝ))) ↔ r.val<1 from Iff.rfl]
  rw [P,lintegral_indicator measurableSet_Iio,lintegral_const,one_mul,Measure.restrict_apply_univ,Measure.volumeIoiPow_apply_Iio]
  norm_num

theorem sphere_ball_direction(ℓ:Ambient9 →L[ℝ] ℝ)(f:ℝ→ℝ≥0∞)(fm:Measurable f):
    (∫⁻x:Ambient9,dirBall ℓ f x)=
      (∫⁻ω:Sphere8,f (ℓ ω.val) ∂sphere8Measure)*ENNReal.ofReal (1/9):=by
  let e:=homeomorphUnitSphereProd Ambient9
  have P(z:Sphere8×Ioi (0:ℝ)):dirBall ℓ f (e.symm z).val=f (ℓ z.1.val)*radialCut z.2:=by
    change dirBall ℓ f ((homeomorphUnitSphereProd Ambient9).symm z).val=_
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    unfold dirBall radialCut
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos z.2.property,mem_sphere_zero_iff_norm.mp z.1.property,mul_one,
      map_smul,smul_eq_mul,mul_div_cancel_left₀ (ℓ z.1.val) z.2.property.ne']
    split_ifs <;>simp
  calc
    _=∫⁻x:({0}ᶜ:Set Ambient9),dirBall ℓ f x.val ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻p,dirBall ℓ f (e.symm p).val ∂sphere8Measure.prod (Measure.volumeIoiPow 8):=by
      have h:=(volume:Measure Ambient9).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        e.measurableEmbedding (fun p=>dirBall ℓ f (e.symm p).val)
      simpa only [e,Homeomorph.symm_apply_apply,sphere8Measure,show Module.finrank ℝ Ambient9=9 by simp [Ambient9],
          show (9:ℕ)-1=8 by decide] using h
    _=_:=by
      simp_rw [P]
      rw [lintegral_prod_mul (f:=fun ω:Sphere8=>f (ℓ ω.val)) (fm.comp (ℓ.continuous.measurable.comp measurable_subtype_coe)).aemeasurable
        radialCut_meas.aemeasurable,radialCut_mass]

def e0:Ambient9:=EuclideanSpace.single 0 1
private theorem e0norm:‖e0‖=1:=by simp [e0]
def axisE(u:Ambient9):Ambient9 ≃ₗᵢ[ℝ] Ambient9:=
    (ℝ ∙ (e0-u))ᗮ.reflection
theorem axisE_maps {u:Ambient9}(un:‖u‖=1):axisE u e0=u:=
  Submodule.reflection_sub (e0norm.trans un.symm)

theorem sphere_direction_rotation (u:Ambient9)(un:‖u‖=1)(f:ℝ→ℝ≥0∞)(fm:Measurable f):
    (∫⁻ω:Sphere8,f (inner ℝ u ω.val) ∂sphere8Measure)=
      ∫⁻ω:Sphere8,f (ω.val 0) ∂sphere8Measure:=by
  let R:=axisE u
  have E(x:Ambient9):dirBall (innerSL ℝ u) f (R x)=dirBall (innerSL ℝ e0) f x:=by
    unfold dirBall
    rw [R.norm_map]
    have J:inner ℝ u (R x)=inner ℝ e0 x:=by
      rw [←axisE_maps un]
      exact R.inner_map_map e0 x
    change (if ‖x‖<1 then f (inner ℝ u (R x)/‖x‖) else 0)=_
    rw [J]
    rfl
  have L:=R.measurePreserving.lintegral_comp_emb R.toMeasurableEquiv.measurableEmbedding (dirBall (innerSL ℝ u) f)
  simp_rw [E] at L
  rw [sphere_ball_direction _ _ fm,sphere_ball_direction _ _ fm] at L
  have N:ENNReal.ofReal (1/9:ℝ)≠0:=by norm_num
  have F:ENNReal.ofReal (1/9:ℝ)≠⊤:=ENNReal.ofReal_ne_top
  have I:=(ENNReal.mul_left_inj N F).mp L
  change (∫⁻ω:Sphere8,f (inner ℝ e0 ω.val) ∂sphere8Measure)=
    ∫⁻ω:Sphere8,f (inner ℝ u ω.val) ∂sphere8Measure at I
  rw [←I]
  apply lintegral_congr
  intro ω
  simp [e0,EuclideanSpace.inner_single_left]

abbrev E8:=EuclideanSpace ℝ (Fin 8)
def flatSplit:(ℝ×E8) ≃ᵐ Ambient9:=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 8→ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 9=>ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 9→ℝ)))

theorem flatSplit_preserving:MeasurePreserving flatSplit:=by
  unfold flatSplit
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 8))).trans
    (((volume_preserving_piFinSuccAbove (fun _:Fin 9=>ℝ) 0).symm).trans (PiLp.volume_preserving_toLp (Fin 9)))

theorem flatSplit_zero(s:ℝ)(v:E8):flatSplit (s,v) 0=s:=by simp [flatSplit];rfl
theorem flatSplit_succ(s:ℝ)(v:E8)(i:Fin 8):flatSplit (s,v) i.succ=v i:=by simp [flatSplit,Fin.succAbove];rfl
theorem flatSplit_norm(s:ℝ)(v:E8):‖flatSplit (s,v)‖=Real.sqrt (s^2+‖v‖^2):=by
  conv_lhs=>rw [←Real.sqrt_sq (norm_nonneg (flatSplit (s,v)))]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,flatSplit_zero]
  simp only [flatSplit_succ]

#print axioms sphere_ball_direction
#print axioms sphere_direction_rotation
#print axioms flatSplit_preserving
#print axioms flatSplit_norm
end AdS5CFT4.Perturbative.IIBCut
