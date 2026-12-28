import AdS5CFT4.Protected.ShearWittenKernel
/-! # Genuine propagating gravitational exchange at two distinct radial vertices
For two independently oriented BF source pairs in two transverse planes:
no formal convolution is used without establishing the inner, double-plane
and joint radial absolute integrability. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ShearWitten
open Real Set Filter MeasureTheory Contact ShearSlice EinsteinShear
def across (a b:Pair) (z r:ℝ) (p:Plane×Plane):=a.leg z p.1*prop z r (p.2-p.1)*b.leg r p.2
def crossPlane (a b:Pair) (z r:ℝ):=∫ p:Plane×Plane,across a b z r p ∂(volume.prod volume)
def wave (b:Pair) (z r:ℝ) (v:Plane):=∫ u:Plane,prop z r (u-v)*b.leg r u
def envelope (b:Pair) (r:ℝ):=4/(π*r^2)*shapeZ b.p r
private lemma meas_prop (z r:ℝ) (v:Plane):Measurable (fun u:Plane=>prop z r (u-v)):=by
  exact prop_meas.comp (f:=fun u:Plane=>((z,r),u-v)) (by fun_prop)
lemma waveL1 (b:Pair) {z r:ℝ} (hz:0<z) (hr:0<r) (v:Plane):Integrable (fun u:Plane=>prop z r (u-v)*b.leg r u):=by
  have M:Measurable (b.leg r):=b.leg_meas.comp (f:=fun u:Plane=>(r,u)) (by fun_prop)
  apply ((translated_L1 hz hr v).mul_const (envelope b r)).mono' (((meas_prop z r v).mul M).aestronglyMeasurable)
  filter_upwards with u
  change ‖prop z r (u-v)*b.leg r u‖≤_;rw [Real.norm_of_nonneg (mul_nonneg (nonnegative hz hr _) (b.leg_pos hr _).le)]
  exact mul_le_mul_of_nonneg_left (b.leg_bound hr u) (nonnegative hz hr _)
lemma pos_integral {α:Type*} [MeasurableSpace α] {μ:Measure α} [NeZero μ] {f:α→ℝ}
    (g:∀ᵐ a ∂μ,0<f a) (h:Integrable f μ):0 < ∫ a,f a ∂μ:=by
  have n:0≤ᵐ[μ] f:=g.mono (fun a ha=>ha.le)
  apply (integral_nonneg_of_ae n).lt_of_ne';intro e
  obtain ⟨a,ha,h0⟩:=(g.and ((integral_eq_zero_iff_of_nonneg_ae n h).mp e)).exists
  exact ha.ne' h0
lemma wave_pos (b:Pair) {z r:ℝ} (hz:0<z) (hr:0<r) (v:Plane):0<wave b z r v:=by
  apply pos_integral _ (waveL1 b hz hr v)
  filter_upwards [volume.ae_ne v] with u hu;exact mul_pos (proper hz hr (sub_ne_zero.mpr hu)) (b.leg_pos hr _)
lemma wave_bound (b:Pair) {z r:ℝ} (hz:0<z) (hr:0<r) (v:Plane):
    wave b z r v≤green z r*envelope b r:=by
  unfold wave;rw [←translated_mass hz hr v,←integral_mul_const]
  apply integral_mono_ae (waveL1 b hz hr v) ((translated_L1 hz hr v).mul_const _)
  exact ae_of_all _ (fun u=>mul_le_mul_of_nonneg_left (b.leg_bound hr u) (nonnegative hz hr _))
lemma across_meas (a b:Pair):Measurable (fun T:(ℝ×ℝ)×(Plane×Plane)=>across a b T.1.1 T.1.2 T.2):=by
  have A:Measurable (fun T:(ℝ×ℝ)×(Plane×Plane)=>a.leg T.1.1 T.2.1):=a.leg_meas.comp (f:=fun T:(ℝ×ℝ)×(Plane×Plane)=>(T.1.1,T.2.1)) (by fun_prop)
  have B:Measurable (fun T:(ℝ×ℝ)×(Plane×Plane)=>b.leg T.1.2 T.2.2):=b.leg_meas.comp (f:=fun T:(ℝ×ℝ)×(Plane×Plane)=>(T.1.2,T.2.2)) (by fun_prop)
  have P:Measurable (fun T:(ℝ×ℝ)×(Plane×Plane)=>prop T.1.1 T.1.2 (T.2.2-T.2.1)):=prop_meas.comp (f:=fun T:(ℝ×ℝ)×(Plane×Plane)=>(T.1,T.2.2-T.2.1)) (by fun_prop)
  exact (A.mul P).mul B
private lemma intone (a b:Pair) (z r:ℝ) (v:Plane):
    (∫ u:Plane,across a b z r (v,u))=a.leg z v*wave b z r v:=by
  unfold across wave;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with u;ring
lemma dbl_L1 (a b:Pair) {z r:ℝ} (hz:0<z) (hr:0<r):
    Integrable (across a b z r) (volume.prod volume):=by
  have M:Measurable (across a b z r):=(across_meas a b).comp (f:=fun p:Plane×Plane=>((z,r),p)) (by fun_prop)
  apply (integrable_prod_iff M.aestronglyMeasurable).mpr;constructor
  · filter_upwards with v
    apply ((waveL1 b hz hr v).const_mul (a.leg z v)).congr;filter_upwards with u;unfold across;ring
  · apply ((a.leg_L1 hz).mul_const (green z r*envelope b r)).mono' (M.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
    filter_upwards with v
    have E (u:Plane):‖across a b z r (v,u)‖=across a b z r (v,u):=Real.norm_of_nonneg (mul_nonneg (mul_nonneg (a.leg_pos hz v).le (nonnegative hz hr _)) (b.leg_pos hr u).le)
    simp_rw [E];rw [intone,Real.norm_of_nonneg (mul_nonneg (a.leg_pos hz v).le (wave_pos b hz hr v).le)]
    exact mul_le_mul_of_nonneg_left (wave_bound b hz hr v) (a.leg_pos hz v).le
lemma plane_eq (a b:Pair) {z r:ℝ} (hz:0<z) (hr:0<r):
    crossPlane a b z r=∫ v,a.leg z v*wave b z r v:=by rw [crossPlane,integral_prod _ (dbl_L1 a b hz hr)];simp_rw [intone]
lemma wave_pair_L1 (a b:Pair) {z r:ℝ} (hz:0<z) (hr:0<r):
    Integrable (fun v=>a.leg z v*wave b z r v):=by simpa only [intone] using (dbl_L1 a b hz hr).integral_prod_left
theorem nonvanishing_vertex (a b:Pair) {z r:ℝ} (hz:0<z) (hr:0<r):
    0 < crossPlane a b z r:=by rw [plane_eq a b hz hr];exact pos_integral (ae_of_all _ (fun v=>mul_pos (a.leg_pos hz v) (wave_pos b hz hr v))) (wave_pair_L1 a b hz hr)
theorem radial_envelope (a b:Pair) {z r:ℝ} (hz:0<z) (hr:0<r):
    crossPlane a b z r≤1/π*(shapeZ a.p z*(r^2*shapeZ b.p r)):=by
  have H:crossPlane a b z r≤(shapeZ a.p z)*(green z r*envelope b r):=by
    rw [plane_eq a b hz hr,←a.leg_mass hz,←integral_mul_const]
    apply integral_mono_ae (wave_pair_L1 _ _ hz hr) ((a.leg_L1 hz).mul_const _);filter_upwards with v
    exact mul_le_mul_of_nonneg_left (wave_bound b hz hr v) (a.leg_pos hz v).le
  have B:0<envelope b r:=by unfold envelope;exact mul_pos (by positivity) (b.shp hr)
  calc _≤_:=H
       _≤ shapeZ a.p z*(r^4/4*envelope b r):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) B.le) (a.shp hz).le
       _=_:=by unfold envelope;field_simp [hr.ne',pi_ne_zero] <;> ring
end AdS5CFT4.Protected.Witten.ShearWitten
#print axioms AdS5CFT4.Protected.Witten.ShearWitten.nonvanishing_vertex
#print axioms AdS5CFT4.Protected.Witten.ShearWitten.radial_envelope
