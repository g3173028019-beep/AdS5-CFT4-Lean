import AdS5CFT4.Protected.TenGreenLocalFlat
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Exact ordinary Euclidean sphere/ball measure (not an assumed
angular probability law). Derive the polar integration bridge for
arbitrary nonnegative observables, permitting unbounded angular kernels.
The flat volume computations will isolate one true axial coordinate and
four spectator coordinates. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local.Axis
open MeasureTheory Set Filter Metric
open scoped ENNReal

abbrev Sphere4:=sphere (0:V5) 1
abbrev angularMeasure:Measure Sphere4:=(volume:Measure V5).toSphere

def dirBall(ℓ:V5 →L[ℝ] ℝ)(f:ℝ→ℝ≥0∞)(x:V5):ℝ≥0∞:=
    if ‖x‖<1 then f (ℓ x/‖x‖) else 0

theorem dirBall_meas (ℓ:V5 →L[ℝ] ℝ){f:ℝ→ℝ≥0∞}(fm:Measurable f):
    Measurable (dirBall ℓ f):=by
  unfold dirBall
  exact (fm.comp (ℓ.continuous.measurable.div continuous_norm.measurable)).piecewise
    (measurableSet_lt continuous_norm.measurable measurable_const) measurable_const

private def radialCut(r:Ioi (0:ℝ)):ℝ≥0∞:=if r.val<1 then 1 else 0
private theorem radialCut_meas:Measurable radialCut:=by
  unfold radialCut
  exact measurable_const.piecewise (measurableSet_lt measurable_subtype_coe measurable_const) measurable_const
private theorem radialCut_mass:
    (∫⁻r:Ioi (0:ℝ),radialCut r ∂Measure.volumeIoiPow 4)=ENNReal.ofReal (1/5):=by
  have P:radialCut=(Iio (⟨1,by norm_num⟩:Ioi (0:ℝ))).indicator (fun _=>1):=by
    ext r
    by_cases h:r.val<1 <;> simp [radialCut,h,show (r < (⟨1,by norm_num⟩:Ioi (0:ℝ))) ↔ r.val<1 from Iff.rfl]
  rw [P,lintegral_indicator measurableSet_Iio,lintegral_const,one_mul,Measure.restrict_apply_univ,Measure.volumeIoiPow_apply_Iio]
  norm_num

theorem sphere_ball_direction(ℓ:V5 →L[ℝ] ℝ)(f:ℝ→ℝ≥0∞)(fm:Measurable f):
    (∫⁻x:V5,dirBall ℓ f x)=
      (∫⁻ω:Sphere4,f (ℓ ω.val) ∂angularMeasure)*ENNReal.ofReal (1/5):=by
  let e:=homeomorphUnitSphereProd V5
  have P(z:Sphere4×Ioi (0:ℝ)):dirBall ℓ f (e.symm z).val=f (ℓ z.1.val)*radialCut z.2:=by
    change dirBall ℓ f ((homeomorphUnitSphereProd V5).symm z).val=_
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    unfold dirBall radialCut
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos z.2.property,mem_sphere_zero_iff_norm.mp z.1.property,mul_one,
      map_smul,smul_eq_mul,mul_div_cancel_left₀ (ℓ z.1.val) z.2.property.ne']
    split_ifs <;>simp
  calc
    _=∫⁻x:({0}ᶜ:Set V5),dirBall ℓ f x.val ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫⁻p,dirBall ℓ f (e.symm p).val ∂angularMeasure.prod (Measure.volumeIoiPow 4):=by
      have h:=(volume:Measure V5).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        e.measurableEmbedding (fun p=>dirBall ℓ f (e.symm p).val)
      simpa only [e,Homeomorph.symm_apply_apply,angularMeasure,show Module.finrank ℝ V5=5 by simp [V5],
          show (5:ℕ)-1=4 by decide] using h
    _=_:=by
      simp_rw [P]
      rw [lintegral_prod_mul (f:=fun ω:Sphere4=>f (ℓ ω.val)) (fm.comp (ℓ.continuous.measurable.comp measurable_subtype_coe)).aemeasurable
        radialCut_meas.aemeasurable,radialCut_mass]

def e0:V5:=EuclideanSpace.single 0 1
abbrev E4:=EuclideanSpace ℝ (Fin 4)
def flatSplit:(ℝ×E4) ≃ᵐ V5:=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 4→ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 5=>ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 5→ℝ)))

theorem flatSplit_preserving:MeasurePreserving flatSplit:=by
  unfold flatSplit
  exact ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 4))).trans
    (((volume_preserving_piFinSuccAbove (fun _:Fin 5=>ℝ) 0).symm).trans (PiLp.volume_preserving_toLp (Fin 5)))

theorem flatSplit_zero(s:ℝ)(v:E4):flatSplit (s,v) 0=s:=by simp [flatSplit];rfl
theorem flatSplit_succ(s:ℝ)(v:E4)(i:Fin 4):flatSplit (s,v) i.succ=v i:=by simp [flatSplit,Fin.succAbove];rfl
theorem flatSplit_norm(s:ℝ)(v:E4):‖flatSplit (s,v)‖=Real.sqrt (s^2+‖v‖^2):=by
  conv_lhs=>rw [←Real.sqrt_sq (norm_nonneg (flatSplit (s,v)))]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,flatSplit_zero]
  simp only [flatSplit_succ]

#print axioms sphere_ball_direction
#print axioms flatSplit_preserving
#print axioms flatSplit_norm
end AdS5CFT4.Protected.TenGreen.Local.Axis
