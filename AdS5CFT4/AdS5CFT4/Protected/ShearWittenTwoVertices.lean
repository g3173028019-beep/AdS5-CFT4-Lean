import AdS5CFT4.Protected.ShearWittenPlaneVertex
/-! # The true six-variable, separated-pair, propagating four-scalar Einstein diagram
We integrate both transverse planes and both bulk radial coordinates. The
pair centers need not coincide. The shear polarization has been selected and
the two spectator translation momenta projected to zero; this is not a
prescription setting the two transverse transfers to zero. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearWitten
open Real Set Filter MeasureTheory Contact ShearSlice EinsteinShear
abbrev radial:=rayMeasure.prod rayMeasure
abbrev planes:Measure (Plane×Plane):=volume.prod volume
abbrev allPoints:=radial.prod planes
def reduced (a b:Pair):=∫ Z:ℝ×ℝ,crossPlane a b Z.1 Z.2 ∂radial
def twoVertices (a b:Pair) (T:(ℝ×ℝ)×(Plane×Plane)):=
  actual T.1.1 a.a a.b a.x T.2.1*prop T.1.1 T.1.2 (T.2.2-T.2.1)*actual T.1.2 b.a b.b b.x T.2.2
def physical (a b:Pair):=∫ T,twoVertices a b T ∂allPoints
lemma positive_radii :∀ᵐ Z:ℝ×ℝ ∂radial,0<Z.1 ∧ 0<Z.2:=by
  apply (Measure.ae_prod_iff_ae_ae (by change MeasurableSet ((Ioi 0) ×ˢ (Ioi 0));exact measurableSet_Ioi.prod measurableSet_Ioi)).2
  have ar:∀ᵐ z:ℝ ∂rayMeasure,0<z:=ae_restrict_mem measurableSet_Ioi
  filter_upwards [ar] with z hz;filter_upwards [ar] with r hr using ⟨hz,hr⟩
lemma radialL1 (a b:Pair):Integrable (fun Z:ℝ×ℝ=>crossPlane a b Z.1 Z.2) radial:=by
  apply (((shapeL1 a.p_pos).1.mul_prod (shapeL1 b.p_pos).2).const_mul (1/π)).mono' ((across_meas a b).stronglyMeasurable.integral_prod_right' (ν:=planes)).aestronglyMeasurable
  filter_upwards [positive_radii] with Z hZ
  change ‖crossPlane a b Z.1 Z.2‖≤_;rw [Real.norm_of_nonneg (nonvanishing_vertex a b hZ.1 hZ.2).le];exact radial_envelope a b hZ.1 hZ.2
lemma jointL1 (a b:Pair):Integrable (fun T:(ℝ×ℝ)×(Plane×Plane)=>across a b T.1.1 T.1.2 T.2) allPoints:=by
  apply (integrable_prod_iff (μ:=radial) (ν:=planes) (f:=fun T:(ℝ×ℝ)×(Plane×Plane)=>across a b T.1.1 T.1.2 T.2) (across_meas a b).aestronglyMeasurable).mpr;constructor
  · filter_upwards [positive_radii] with Z h;exact dbl_L1 a b h.1 h.2
  · apply (radialL1 a b).congr;filter_upwards [positive_radii] with Z hZ
    change crossPlane a b Z.1 Z.2=_;unfold crossPlane;apply integral_congr_ae;filter_upwards with p
    exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (a.leg_pos hZ.1 _).le (nonnegative hZ.1 hZ.2 _)) (b.leg_pos hZ.2 _).le)).symm
lemma true_vertices_ae (a b:Pair):twoVertices a b=ᵐ[allPoints]
    (fun T=>(V a.a a.b*V b.a b.b)*across a b T.1.1 T.1.2 T.2):=by
  have R:∀ᵐ T:(ℝ×ℝ)×(Plane×Plane) ∂allPoints,0<T.1.1 ∧ 0<T.1.2:=Measure.quasiMeasurePreserving_fst.ae positive_radii
  filter_upwards [R] with T h;unfold twoVertices across;rw [a.read h.1,b.read h.2];ring
theorem actual_vertices_L1 (a b:Pair):Integrable (twoVertices a b) allPoints:=by
  apply ((jointL1 a b).const_mul (V a.a a.b*V b.a b.b)).congr;exact (true_vertices_ae a b).symm
theorem actual_vertices_eq (a b:Pair):physical a b=V a.a a.b*V b.a b.b*reduced a b:=by
  unfold physical;rw [integral_congr_ae (true_vertices_ae a b),integral_const_mul,integral_prod _ (jointL1 a b)];rfl
theorem reduced_upper (a b:Pair):reduced a b≤1/(432*π*a.p^3*b.p^2):=by
  let bound:=fun Z:ℝ×ℝ=>(1/π)*(shapeZ a.p Z.1*(Z.2^2*shapeZ b.p Z.2))
  have g:=((shapeL1 a.p_pos).1.mul_prod (shapeL1 b.p_pos).2).const_mul (1/π)
  have B:(fun Z:ℝ×ℝ=>crossPlane a b Z.1 Z.2)≤ᵐ[radial] bound:=positive_radii.mono (fun _ h=>radial_envelope a b h.1 h.2)
  calc reduced a b≤∫ Z,bound Z ∂radial:=integral_mono_ae (radialL1 a b) g B
       _=_:=by unfold bound;rw [integral_const_mul,integral_prod_mul (μ:=rayMeasure) (ν:=rayMeasure) (shapeZ a.p) (fun r:ℝ=>r^2*shapeZ b.p r),(raw_moments a.p_pos).1,(raw_moments b.p_pos).2];ring
theorem reduced_pos (a b:Pair):0 < reduced a b:=by
  haveI : NeZero radial:=by
    constructor;intro e
    have H:=integral_prod_mul (μ:=rayMeasure) (ν:=rayMeasure) (shapeZ a.p) (shapeZ b.p)
    change (∫ Z:ℝ×ℝ,shapeZ a.p Z.1*shapeZ b.p Z.2 ∂radial)=_ at H
    rw [e,(raw_moments a.p_pos).1,(raw_moments b.p_pos).1] at H
    simp only [integral_zero_measure] at H
    have PA:=a.p_pos;have PB:=b.p_pos;exact (show 0<(1/(6*a.p^3))*(1/(6*b.p^3)) by positivity).ne H
  exact pos_integral (positive_radii.mono (fun Z h=>nonvanishing_vertex a b h.1 h.2)) (radialL1 a b)
theorem physical_nonzero (a b:Pair):physical a b≠0:=by rw [actual_vertices_eq];exact mul_ne_zero (mul_ne_zero a.nonzero b.nonzero) (reduced_pos a b).ne'
end AdS5CFT4.Protected.Witten.ShearWitten
#print axioms AdS5CFT4.Protected.Witten.ShearWitten.actual_vertices_L1
#print axioms AdS5CFT4.Protected.Witten.ShearWitten.physical_nonzero
#print axioms AdS5CFT4.Protected.Witten.ShearWitten.reduced_upper
