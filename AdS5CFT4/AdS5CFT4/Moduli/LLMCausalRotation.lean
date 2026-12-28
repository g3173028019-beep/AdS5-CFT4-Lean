import AdS5CFT4.Moduli.LLMCausalMomentMax
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! Direction of the weighted moment is selected by a genuine
Lebesgue-preserving rotation of the displacement plane, so the sharp
halfplane bound controls the vector norm, not just one component. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Causal
open Real Set MeasureTheory Filter
open Complex

def rotated(E:Set ℂ)(c:Circle):Set ℂ:=(rotation c).symm ⁻¹' E

theorem rotated_meas {E:Set ℂ}(em:MeasurableSet E)(c:Circle):MeasurableSet (rotated E c):=
  (rotation c).symm.continuous.measurable em

theorem rotated_volume {E:Set ℂ}(em:MeasurableSet E)(c:Circle):
    volume (rotated E c)=volume E:=
  (rotation c).symm.measurePreserving.measure_preimage em.nullMeasurableSet

theorem rotation_kernel(c:Circle)(y:ℝ)(p:ℂ):K y (rotation c p)=K y p:=by
  unfold K
  rw [LinearIsometryEquiv.norm_map]

theorem rotated_mass {E:Set ℂ}(em:MeasurableSet E)(c:Circle)(y:ℝ):
    mass (rotated E c) y=mass E y:=by
  rw [mass,mass,←integral_indicator (rotated_meas em c),←integral_indicator em,
    ←(rotation c).measurePreserving.integral_comp' (f:=(rotation c).toMeasurableEquiv)]
  -- Only the first integral is transported; use the inverse rotation
  -- to return the fixed source indicator if the rewrite chose the other side.
  apply integral_congr_ae
  filter_upwards with p
  have H:rotation c p∈rotated E c↔p∈E:=by
    change (rotation c).symm (rotation c p)∈E↔p∈E
    rw [LinearIsometryEquiv.symm_apply_apply]
  change (rotated E c).indicator (K y) (rotation c p)=E.indicator (K y) p
  by_cases hp:p∈E
  · rw [indicator_of_mem (H.mpr hp),indicator_of_mem hp,rotation_kernel]
  · rw [indicator_of_notMem (fun h=>hp (H.mp h)),indicator_of_notMem hp]

theorem rotated_im_moment {E:Set ℂ}(em:MeasurableSet E)(c:Circle){y:ℝ}(yp:0<y):
    imMoment (rotated E c) y=(c:ℂ).re*imMoment E y+(c:ℂ).im*reMoment E y:=by
  unfold imMoment reMoment
  rw [←integral_indicator (rotated_meas em c),
    ←(rotation c).measurePreserving.integral_comp' (f:=(rotation c).toMeasurableEquiv)]
  calc
    _=∫p in E,((c:ℂ).re*(p.im*K y p)+(c:ℂ).im*(p.re*K y p)):=by
      rw [←integral_indicator em]
      apply integral_congr_ae
      filter_upwards with p
      have H:rotation c p∈rotated E c↔p∈E:=by
        change (rotation c).symm (rotation c p)∈E↔p∈E
        rw [LinearIsometryEquiv.symm_apply_apply]
      change (rotated E c).indicator (fun p=>p.im*K y p) (rotation c p)=_
      by_cases hp:p∈E
      · rw [indicator_of_mem (H.mpr hp),indicator_of_mem hp,rotation_kernel,rotation_apply,Complex.mul_im]
        ring
      · rw [indicator_of_notMem (fun h=>hp (H.mp h)),indicator_of_notMem hp]
    _=_:=by
      rw [integral_add ((im_integrable yp).const_mul _).integrableOn ((re_integrable yp).const_mul _).integrableOn,
        integral_const_mul,integral_const_mul]

def momentNorm(E:Set ℂ)(y:ℝ):ℝ:=sqrt (reMoment E y^2+imMoment E y^2)
theorem moment_norm_sq(E:Set ℂ)(y:ℝ):momentNorm E y^2=reMoment E y^2+imMoment E y^2:=
  sq_sqrt (by positivity)

theorem norm_direction (E:Set ℂ)(y:ℝ)(hn:0<momentNorm E y):
    ∃c:Circle,(c:ℂ).re*imMoment E y+(c:ℂ).im*reMoment E y=momentNorm E y:=by
  let a:ℂ:=⟨imMoment E y/momentNorm E y,reMoment E y/momentNorm E y⟩
  have h:‖a‖=1:=by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [←pow_two]
    change (imMoment E y/momentNorm E y)^2+(reMoment E y/momentNorm E y)^2=1^2
    rw [div_pow,div_pow,←add_div,add_comm,←moment_norm_sq]
    field_simp [hn.ne']
  refine ⟨⟨a,show a∈Submonoid.unitSphere ℂ by simpa [Submonoid.unitSphere] using h⟩,?_⟩
  change imMoment E y/momentNorm E y*imMoment E y+reMoment E y/momentNorm E y*reMoment E y=_
  calc
    _=(reMoment E y^2+imMoment E y^2)/momentNorm E y:=by ring
    _=_:=by rw [←moment_norm_sq];field_simp [hn.ne']

theorem sharp_vector_moment {E:Set ℂ}(em:MeasurableSet E)(ep:0<volume E)(ef:volume E≠⊤)
    {y:ℝ}(yp:0<y):
    momentNorm E y<y*sqrt (mass E y*(1-mass E y)):=by
  by_cases hn:0<momentNorm E y
  · obtain ⟨c,hc⟩:=norm_direction E y hn
    have eh:=rotated_volume em c
    have H:=sharp_im_moment (rotated_meas em c) (eh.symm ▸ ep) (eh.symm ▸ ef) yp
    rw [rotated_mass em c,rotated_im_moment em c yp,hc] at H
    exact H
  · rw [show momentNorm E y=0 from le_antisymm (not_lt.mp hn) (sqrt_nonneg _)]
    obtain ⟨fp,fl⟩:=mass_in_unit em ep ef yp
    positivity

#print axioms rotated_mass
#print axioms rotated_im_moment
#print axioms sharp_vector_moment
end AdS5CFT4.Moduli.LLM.Causal
