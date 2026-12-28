import AdS5CFT4.Moduli.LLMWaveDroplet
/-! Genuine rotation/reflection covariance of the source
convolutions for concentric black domains. Both the scalar and
the original one-form come from the same radial color function. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Real Set MeasureTheory Complex
open scoped ComplexConjugate
open HalfPlane (fieldX fieldY)
open Causal

def radialColor(D:Set ℂ):Prop:=∀(p q:ℂ),‖p‖=‖q‖→(p∈D↔q∈D)

theorem seen_rotated {D:Set ℂ}(rad:radialColor D)(c:Circle)(r:ℝ):
    seen D (rotation c (r:ℂ))=rotated (seen D (r:ℂ)) c:=by
  ext p
  change rotation c (r:ℂ)-p∈D↔(r:ℂ)-(rotation c).symm p∈D
  apply rad
  have E:rotation c ((r:ℂ)-(rotation c).symm p)=rotation c (r:ℂ)-p:=by
    rw [map_sub,LinearIsometryEquiv.apply_symm_apply]
  rw [←E,LinearIsometryEquiv.norm_map]

theorem seen_conj {D:Set ℂ}(rad:radialColor D)(r:ℝ)(p:ℂ):
    conj p∈seen D (r:ℂ)↔p∈seen D (r:ℂ):=by
  change (r:ℂ)-conj p∈D↔(r:ℂ)-p∈D
  apply rad
  rw [show (r:ℂ)-conj p=conj ((r:ℂ)-p) by simp,Complex.norm_conj]

theorem radial_im_zero {D:Set ℂ}(dm:MeasurableSet D)(rad:radialColor D)(r y:ℝ):
    imMoment (seen D (r:ℂ)) y=0:=by
  let E:=seen D (r:ℂ)
  let f:ℂ→ℝ:=E.indicator (fun p:ℂ=>p.im*K y p)
  have H:(∫p:ℂ,f (conj p))=∫p:ℂ,f p:=
    Complex.conjLIE.measurePreserving.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding f
  have eq(p:ℂ):f (conj p)= -f p:=by
    have hp:=seen_conj rad r p
    by_cases h:p∈E
    · dsimp only [f];rw [indicator_of_mem (hp.mpr h),indicator_of_mem h]
      simp [K,Complex.norm_conj]
    · dsimp only [f];rw [indicator_of_notMem (fun a=>h (hp.mp a)),indicator_of_notMem h,neg_zero]
  simp_rw [eq] at H
  rw [integral_neg] at H
  unfold imMoment
  rw [←integral_indicator (seen_meas dm (r:ℂ))]
  change (∫p:ℂ,f p)=0
  linarith

theorem rotated_re_moment {E:Set ℂ}(em:MeasurableSet E)(c:Circle){y:ℝ}(yp:0<y):
    reMoment (rotated E c) y=(c:ℂ).re*reMoment E y-(c:ℂ).im*imMoment E y:=by
  unfold imMoment reMoment
  rw [←integral_indicator (rotated_meas em c),
    ←(rotation c).measurePreserving.integral_comp' (f:=(rotation c).toMeasurableEquiv)]
  calc
    _=∫p in E,((c:ℂ).re*(p.re*K y p)-(c:ℂ).im*(p.im*K y p)):=by
      rw [←integral_indicator em]
      apply integral_congr_ae
      filter_upwards with p
      have H:rotation c p∈rotated E c↔p∈E:=by
        change (rotation c).symm (rotation c p)∈E↔p∈E
        rw [LinearIsometryEquiv.symm_apply_apply]
      change (rotated E c).indicator (fun p=>p.re*K y p) (rotation c p)=_
      by_cases hp:p∈E
      · rw [indicator_of_mem (H.mpr hp),indicator_of_mem hp,rotation_kernel,rotation_apply,Complex.mul_re]
        ring
      · rw [indicator_of_notMem (fun h=>hp (H.mp h)),indicator_of_notMem hp]
    _=_:=by
      rw [integral_sub ((re_integrable yp).const_mul _).integrableOn ((im_integrable yp).const_mul _).integrableOn,
        integral_const_mul,integral_const_mul]

theorem rotated_scalar {D:Set ℂ}(dm:MeasurableSet D)(rad:radialColor D)(c:Circle)(r y:ℝ):
    zfield D (rotation c (r:ℂ)) y=zfield D (r:ℂ) y:=by
  unfold zfield filling
  rw [seen_rotated rad c r]
  exact congrArg (fun v:ℝ=>1/2-v) (rotated_mass (seen_meas dm (r:ℂ)) c y)

theorem rotated_connection {D:Set ℂ}(dm:MeasurableSet D)(rad:radialColor D)(c:Circle)(r:ℝ){y:ℝ}(yp:0<y):
    fieldX D (rotation c (r:ℂ)) y= -((c:ℂ).im)*fieldY D (r:ℂ) y ∧
    fieldY D (rotation c (r:ℂ)) y=((c:ℂ).re)*fieldY D (r:ℂ) y:=by
  have E:=seen_rotated rad c r
  have I:=rotated_im_moment (seen_meas dm (r:ℂ)) c yp
  have R:=rotated_re_moment (seen_meas dm (r:ℂ)) c yp
  rw [←E,radial_im_zero dm rad r y,(actual_field_moments D _ y).1,(actual_field_moments D _ y).2] at I
  rw [←E,radial_im_zero dm rad r y,(actual_field_moments D (rotation c (r:ℂ)) y).2,
    (actual_field_moments D (r:ℂ) y).2] at R
  have J:y^2≠0:=pow_ne_zero 2 yp.ne'
  constructor
  · apply (mul_left_cancel₀ J)
    ring_nf at I ⊢
    linarith
  · apply (mul_left_cancel₀ J)
    ring_nf at R ⊢
    linarith

#print axioms seen_rotated
#print axioms radial_im_zero
#print axioms rotated_scalar
#print axioms rotated_connection
end AdS5CFT4.Moduli.LLM.Wave
