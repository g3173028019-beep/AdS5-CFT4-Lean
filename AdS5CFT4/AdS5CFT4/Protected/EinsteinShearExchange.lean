import AdS5CFT4.Protected.EinsteinShearWard
import AdS5CFT4.Protected.EinsteinShearGreen
import AdS5CFT4.Gauge.DirectStressDictionary
/-! # A genuine zero-momentum Einstein exchange, coupled to four BF-normalized scalar legs
Two independent scalar pairs couple through the off-diagonal graviton in the
zero boundary momentum fiber. The momentum-conserving delta/coordinate
volume of the whole fiber is stripped, not integrated a second time. The
result has convergent radial integrals and a strictly positive reduced shape.
This projection does not determine other stress helicities or the full exchange. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.EinsteinShear
open Real Set Filter MeasureTheory Contact
lemma shapeZ_nonneg {p z:ℝ} (hp:0<p) (hz:0<z):0 ≤ shapeZ p z:=by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using (shape_pos hp hz ht).le
lemma shapeL1 {p:ℝ} (hp:0<p):Integrable (shapeZ p) rayMeasure ∧ Integrable (fun z:ℝ=>z^2*shapeZ p z) rayMeasure:=by
  constructor <;> apply Integrable.of_integral_ne_zero
  · rw [(raw_moments hp).1];positivity
  · rw [(raw_moments hp).2];positivity
def innerDensity (p q:ℝ) (Z:ℝ×ℝ):=shapeZ p Z.1*green Z.1 Z.2*shapeZ q Z.2
def diagram (p q:ℝ):=∫ Z,innerDensity p q Z ∂(rayMeasure.prod rayMeasure)
def vertex (i j:I) (a b:E4):= -48*π^2*BF.normC^2*(a i-b i)*(a j-b j)
def projectedDiagram (i j:I) (a b c e:E4):=∫ z,source i j a b z*field (source i j c e) z ∂rayMeasure
private lemma joint_bound {p q z r:ℝ} (hp:0<p) (hq:0<q) (hz:0<z) (hr:0<r):
    ‖innerDensity p q (z,r)‖≤(1/4:ℝ)*((z^2*shapeZ p z)*(r^2*shapeZ q r)):=by
  have A:=shapeZ_nonneg hp hz;have B:=shapeZ_nonneg hq hr
  unfold innerDensity;simp only [Real.norm_of_nonneg (mul_nonneg (mul_nonneg A (green_nonneg _ _)) B)]
  nlinarith only [mul_le_mul_of_nonneg_right (green_bound z r) (mul_nonneg A B)]
private lemma positive_radii :∀ᵐ Z:ℝ×ℝ ∂rayMeasure.prod rayMeasure,0<Z.1 ∧ 0<Z.2:=by
  apply (Measure.ae_prod_iff_ae_ae (by change MeasurableSet ((Ioi 0) ×ˢ (Ioi 0));exact measurableSet_Ioi.prod measurableSet_Ioi)).2
  have ar:∀ᵐ z:ℝ ∂rayMeasure,0<z:=ae_restrict_mem measurableSet_Ioi
  filter_upwards [ar] with z hz;filter_upwards [ar] with r hr using ⟨hz,hr⟩
theorem diagramL1 {p q:ℝ} (hp:0<p) (hq:0<q):Integrable (innerDensity p q) (rayMeasure.prod rayMeasure):=by
  have meas (p:ℝ):StronglyMeasurable (shapeZ p):=by
    have A:Measurable (fun x:ℝ×ℝ=>shape p x.1 x.2):=by unfold shape;fun_prop
    exact A.stronglyMeasurable.integral_prod_right'
  apply (((shapeL1 hp).2.mul_prod (shapeL1 hq).2).const_mul (1/4:ℝ)).mono'
    (by apply Measurable.aestronglyMeasurable;unfold innerDensity green;fun_prop (disch:=first | exact (meas _).measurable))
  filter_upwards [positive_radii] with Z hZ using joint_bound hp hq hZ.1 hZ.2

theorem mass_bound {p q:ℝ} (hp:0<p) (hq:0<q): diagram p q≤1/(20736*p^2*q^2):=by
  have g:=(shapeL1 hp).2.mul_prod (shapeL1 hq).2
  unfold diagram
  let B:=fun x:ℝ×ℝ=>(1/4:ℝ)*((x.1^2*shapeZ p x.1)*(x.2^2*shapeZ q x.2))
  have hh:innerDensity p q≤ᵐ[rayMeasure.prod rayMeasure] B:=positive_radii.mono (fun x hx=>
    (le_abs_self _).trans (joint_bound hp hq hx.1 hx.2))
  calc _≤∫ x,B x ∂(rayMeasure.prod rayMeasure):=integral_mono_ae (diagramL1 hp hq) (g.const_mul _) hh
       _=_:=by unfold B;rw [integral_const_mul,integral_prod_mul (μ:=rayMeasure) (ν:=rayMeasure) (fun x:ℝ=>x^2*shapeZ p x) (fun x:ℝ=>x^2*shapeZ q x),(raw_moments hp).2,(raw_moments hq).2];ring

theorem actual_two_vertices {i j:I} (ij:i≠j) {a b c e:E4} (ab:a≠b) (ce:c≠e):
    projectedDiagram i j a b c e=vertex i j a b*vertex i j c e*diagram (dist a b^2) (dist c e^2):=by
  have ar:∀ᵐ z:ℝ ∂rayMeasure,0<z:=ae_restrict_mem measurableSet_Ioi
  have A:=sq_pos_of_pos (dist_pos.mpr ab);have B:=sq_pos_of_pos (dist_pos.mpr ce)
  have E (z:ℝ):field (source i j c e) z=vertex i j c e*(∫ r,green z r*shapeZ (dist c e^2) r ∂rayMeasure):=by
    rw [field,←integral_const_mul];apply integral_congr_ae
    filter_upwards [ar] with r hr;rw [true_source hr ij,vertex];ring
  unfold projectedDiagram diagram
  rw [integral_prod _ (diagramL1 A B),←integral_const_mul]
  apply integral_congr_ae;filter_upwards [ar] with z hz
  rw [true_source hz ij,E]
  have F (r:ℝ):innerDensity (dist a b^2) (dist c e^2) (z,r)=shapeZ (dist a b^2) z*(green z r*shapeZ (dist c e^2) r):=by unfold innerDensity;ring
  simp_rw [F,integral_const_mul];unfold vertex;ring

/-- Once the measured spin-two C_T has been identified, the bulk inverse
kinetic prefactor follows from the very same Einstein-Hilbert shear action. -/
theorem kinetic_CT {L G C:ℝ} (hL:0<L) (hG:0<G) (t u:ℝ) (hu:0<t^2+u^2)
    (dict:Tendsto (fun z=>AdS5CFT4.Gauge.DirectStress.normalGenerating L G z t u) (nhdsWithin 0 (Ioi 0))
     (nhds (∫ p:ℝ×ℝ,AdS5CFT4.Gauge.TT.stressKernel C (AdS5CFT4.Gauge.ShearPlane.position t u p) 1 2 1 2))):
    16*π*G/L^3=80/(π^2*C):=by
  rw [AdS5CFT4.Gauge.DirectStress.identify_CT hL hG C t u hu dict];field_simp [pi_ne_zero,hL.ne',hG.ne'];ring
end AdS5CFT4.Protected.Witten.EinsteinShear
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.actual_two_vertices
#print axioms AdS5CFT4.Protected.Witten.EinsteinShear.kinetic_CT
