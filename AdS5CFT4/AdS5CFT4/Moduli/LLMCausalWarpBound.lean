import AdS5CFT4.Moduli.LLMCausalRotation
import AdS5CFT4.Moduli.LLMWavePolarMetric
/-! The strict bound is bound to the original LLM connection and
warp determined by the same measurable droplet. It is not an
extra assumed regularity condition on Vφ. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Causal
open Real Set MeasureTheory
open HalfPlane (fieldX fieldY)

theorem seen_volume {D:Set ℂ}(dm:MeasurableSet D)(w:ℂ):
    volume (seen D w)=volume D:=
  ((volume:Measure ℂ).measurePreserving_sub_left w).measure_preimage dm.nullMeasurableSet

theorem actual_field_moments(D:Set ℂ)(w:ℂ)(y:ℝ):
    imMoment (seen D w) y= -y^2*fieldX D w y ∧
    reMoment (seen D w) y=y^2*fieldY D w y:=by
  unfold imMoment reMoment fieldX fieldY
  simp_rw [im_kernel_eq,re_kernel_eq,integral_const_mul]
  exact ⟨trivial,trivial⟩

theorem strict_warp_range {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)
    (w:ℂ){y:ℝ}(yp:0<y):-(1/2)<zfield D w y ∧ zfield D w y<1/2:=by
  have S:=seen_volume dm w
  obtain ⟨p,l⟩:=mass_in_unit (seen_meas dm w) (S.symm ▸ dp) (S.symm ▸ df) yp
  change 0<filling D w y at p
  change filling D w y<1 at l
  unfold zfield
  constructor <;>linarith

theorem actual_inverse_warp_sq {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)
    (w:ℂ){y:ℝ}(yp:0<y):
    ((hInv y (zfield D w y))⁻¹)^2=filling D w y*(1-filling D w y)/y^2:=by
  obtain ⟨l,u⟩:=strict_warp_range dm dp df w yp
  have z:0<1-4*(zfield D w y)^2:=by nlinarith [sq_lt_sq₀ (abs_nonneg (zfield D w y)) (by norm_num:0≤(1/2:ℝ)) |>.mpr (abs_lt.mpr ⟨l,u⟩),sq_abs (zfield D w y)]
  unfold hInv
  rw [inv_div,div_pow,sq_sqrt z.le]
  unfold zfield
  field_simp [yp.ne']
  ring

theorem true_connection_strict {D:Set ℂ}(dm:MeasurableSet D)(dp:0<volume D)(df:volume D≠⊤)
    (w:ℂ){y:ℝ}(yp:0<y):
    fieldX D w y^2+fieldY D w y^2<((hInv y (zfield D w y))⁻¹)^2:=by
  have S:=seen_volume dm w
  have H:=sharp_vector_moment (seen_meas dm w) (S.symm ▸ dp) (S.symm ▸ df) yp
  obtain ⟨fp,fl⟩:=mass_in_unit (seen_meas dm w) (S.symm ▸ dp) (S.symm ▸ df) yp
  have J:momentNorm (seen D w) y^2<(y*sqrt (mass (seen D w) y*(1-mass (seen D w) y)))^2:=
    (sq_lt_sq₀ (sqrt_nonneg _) (by positivity)).mpr H
  rw [moment_norm_sq,(actual_field_moments D w y).1,(actual_field_moments D w y).2] at J
  simp only [mul_pow,sq_sqrt (show 0≤mass (seen D w) y*(1-mass (seen D w) y) by positivity)] at J
  rw [actual_inverse_warp_sq dm dp df w yp]
  change _<mass (seen D w) y*(1-mass (seen D w) y)/y^2
  apply (lt_div_iff₀ (sq_pos_of_pos yp)).2
  have R:0<y^2:=by positivity
  apply lt_of_mul_lt_mul_left (a:=y^2) ?_ R.le
  convert J using 1 <;>ring

#print axioms strict_warp_range
#print axioms actual_inverse_warp_sq
#print axioms true_connection_strict
end AdS5CFT4.Moduli.LLM.Causal
