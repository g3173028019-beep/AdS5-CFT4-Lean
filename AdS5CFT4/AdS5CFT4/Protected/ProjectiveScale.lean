import AdS5CFT4.Protected.FourSchwingerTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Positive projective gauge change in the four Schwinger variables
Set t=(r,rx,ry,rz). The Jacobian r³ follows from the actual positive-cone
three-dimensional Haar dilation, not formal power counting. Absolute
integrability is transported, licensing the subsequent scale integration. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four
open MeasureTheory Set Filter
open scoped Topology Pointwise
abbrev Shape := ℝ×Pair
abbrev triples : Measure Shape := rayMeasure.prod pairs
private local instance : Measure.IsAddHaarMeasure (volume : Measure Pair) := by
  change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure ℝ))
  infer_instance
private local instance : Measure.IsAddHaarMeasure (volume : Measure Shape) := by
  change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure Pair))
  infer_instance
def cone : Set Shape := Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)
theorem cone_measurable : MeasurableSet cone := measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi)
theorem triple_restriction : triples=volume.restrict cone := by
  unfold triples pairs rayMeasure cone;rw [Measure.prod_restrict,Measure.prod_restrict];rfl
theorem cone_ae : ∀ᵐ a:Shape ∂triples, a∈cone := by rw [triple_restriction];exact ae_restrict_mem cone_measurable
theorem cone_invariant {r : ℝ} (hr : 0<r) (a:Shape) : r • a ∈ cone ↔ a∈cone := by
  change 0<r*a.1 ∧ 0<r*a.2.1 ∧ 0<r*a.2.2 ↔ 0<a.1 ∧ 0<a.2.1 ∧ 0<a.2.2
  simp [hr]
theorem rescale_three {r:ℝ} (hr : 0<r) (g : Shape→ℝ) :
    (∫ a,r^3*g (r • a) ∂triples)=∫ a,g a ∂triples := by
  have E : r • cone=cone := by
    ext a;rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne',cone_invariant (inv_pos.mpr hr)]
  have d : Module.finrank ℝ Shape=3 := by simp [Shape,Pair,Module.finrank_prod]
  rw [integral_const_mul,triple_restriction,Measure.setIntegral_comp_smul_of_pos volume g cone hr,
    E,d,smul_eq_mul];field_simp

theorem integrable_rescale {r:ℝ} (hr : 0<r) {g : Shape→ℝ} (h : Integrable g triples) :
    Integrable (fun a:Shape => r^3*g (r • a)) triples := by
  rw [triple_restriction] at h ⊢
  apply Integrable.const_mul _ _
  apply (integrable_indicator_iff cone_measurable).1
  have H := (integrable_comp_smul_iff volume (cone.indicator g) hr.ne').2
    ((integrable_indicator_iff cone_measurable).2 h)
  refine H.congr (Eventually.of_forall fun a=>?_)
  by_cases ha : a∈cone <;> simp [Set.indicator,ha,(cone_invariant hr a).not,cone_invariant hr]

def coords (r:ℝ) (a:Shape) : Params := ((r,a.1),a.2)
def pull (f:Params→ℝ) (r:ℝ) (a:Shape) := r^3 * f (coords r (r • a))

theorem projective_swap {f:Params→ℝ} (hm : Measurable f) (hI : Integrable f rays) :
    (∫ t,f t ∂rays)=∫ a,(∫ r,pull f r a ∂rayMeasure) ∂triples := by
  let g (p:ℝ×Shape) := f (coords p.1 p.2)
  let μ := rayMeasure.prod triples
  have ma := measurePreserving_prodAssoc rayMeasure rayMeasure pairs
  have H : Integrable g μ := (ma.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).1 hI
  have E : (∫ t,f t ∂rays)=∫ p,g p ∂μ := ma.integral_comp' g
  have I : Integrable (Function.uncurry (pull f)) μ := by
    apply (integrable_prod_iff (by unfold Function.uncurry pull coords;fun_prop : AEStronglyMeasurable _ μ)).2
    constructor
    · filter_upwards [H.prod_right_ae,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))]
        with r hR hr using integrable_rescale hr hR
    · apply H.integral_norm_prod_left.congr
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
      have e := rescale_three (show 0<r from hr) (fun a=>‖f (coords r a)‖)
      change (∫ a,‖f (coords r a)‖ ∂triples)=(∫ a,‖r^3*f (coords r (r • a))‖ ∂triples)
      simp_rw [norm_mul,Real.norm_of_nonneg (pow_nonneg (le_of_lt hr) 3)];exact e.symm
  rw [E,integral_prod _ H,←integral_integral_swap I]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  exact (rescale_three hr (fun a=>f (coords r a))).symm

end AdS5CFT4.Protected.Witten.Contact.Four
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.projective_swap
