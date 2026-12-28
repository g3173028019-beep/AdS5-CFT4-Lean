import AdS5CFT4.Moduli.LLMEdgeZoom
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! The genuinely binary crossing of two straight interfaces in the
original LLM plane. Black quadrants are Re(p) Im(p)>0, with opposite
quadrants white. No gray color is assigned to any positive-measure
region. Each line is null for the actual Lebesgue measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Crossing
open Real Set MeasureTheory Filter Complex
open scoped Topology ComplexConjugate

def black:Set ℂ:={p|0<p.re*p.im}
theorem black_meas:MeasurableSet black:=
  measurableSet_lt measurable_const (Complex.continuous_re.mul Complex.continuous_im).measurable

theorem vertical_line_null(w:ℂ):∀ᵐ p:ℂ,(w-p).re≠0:=by
  let L:Set (ℝ×ℝ):={w.re}×ˢ univ
  have N:(volume:Measure (ℝ×ℝ)) L=0:=by
    rw [Measure.volume_eq_prod]
    simp [L,Measure.prod_prod]
  have M:MeasurableSet L:=by
    rw [show L=((Prod.fst : ℝ×ℝ→ℝ) ⁻¹' {w.re}) by ext p;simp [L]]
    exact measurable_fst (measurableSet_singleton _)
  have Q:volume (Complex.measurableEquivRealProd ⁻¹' L)=0:=
    (Complex.volume_preserving_equiv_real_prod.measure_preimage M.nullMeasurableSet).trans N
  have A:∀ᵐ p:ℂ,p∉Complex.measurableEquivRealProd ⁻¹' L:=ae_iff.mpr (by
    simp only [not_not]
    exact Q)
  filter_upwards [A] with p P
  simpa [L,Complex.sub_re,sub_eq_zero,eq_comm] using P

theorem away_axes(w:ℂ):∀ᵐ p:ℂ,(w-p).re*(w-p).im≠0:=by
  filter_upwards [vertical_line_null w,HalfPlane.plane_line_null w] with p a b
  exact mul_ne_zero a b

/-- Integrating a measurable function after either coordinate reflection
is the original Lebesgue integral. -/
theorem integral_conjugate(f:ℂ→ℝ):(∫p:ℂ,f (conj p))=∫p:ℂ,f p:=
  Complex.conjLIE.measurePreserving.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding f
theorem integral_other_reflect(f:ℂ→ℝ):(∫p:ℂ,f (-conj p))=∫p:ℂ,f p:=by
  exact (integral_conjugate (fun q=>f (-q))).trans (integral_neg_eq_self f volume)

theorem kernel_reflections(y:ℝ)(p:ℂ):
    K y (conj p)=K y p ∧ K y (-conj p)=K y p:=by
  simp [K,norm_conj]

theorem seen_reflect_horizontal(x:ℝ)(p:ℂ)(off:((⟨x,0⟩:ℂ)-p).re*((⟨x,0⟩:ℂ)-p).im≠0):
    conj p∈seen black ⟨x,0⟩ ↔ p∉seen black ⟨x,0⟩:=by
  change 0<((⟨x,0⟩:ℂ)-conj p).re*((⟨x,0⟩:ℂ)-conj p).im ↔
    ¬0<((⟨x,0⟩:ℂ)-p).re*((⟨x,0⟩:ℂ)-p).im
  simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,zero_sub,sub_neg_eq_add,zero_add] at off ⊢
  constructor
  · intro h h';nlinarith
  · intro h;have hn:=lt_of_le_of_ne (le_of_not_gt h) off;nlinarith

theorem seen_reflect_vertical(x:ℝ)(p:ℂ)(off:((⟨0,x⟩:ℂ)-p).re*((⟨0,x⟩:ℂ)-p).im≠0):
    -conj p∈seen black ⟨0,x⟩ ↔ p∉seen black ⟨0,x⟩:=by
  change 0<((⟨0,x⟩:ℂ)-(-conj p)).re*((⟨0,x⟩:ℂ)-(-conj p)).im ↔
    ¬0<((⟨0,x⟩:ℂ)-p).re*((⟨0,x⟩:ℂ)-p).im
  simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
    neg_neg,zero_sub,sub_neg_eq_add,Complex.add_re,Complex.add_im,zero_add] at off ⊢
  constructor
  · intro h h';nlinarith
  · intro h;have hn:=lt_of_le_of_ne (le_of_not_gt h) off;nlinarith

theorem axis_horizontal(x:ℝ){y:ℝ}(hy:0<y):
    zfield black ⟨x,0⟩ y=0:=by
  let w:ℂ:=⟨x,0⟩
  let D:=seen black w
  let f:=D.indicator (K y)
  have J:(∫p:ℂ,f (conj p))=∫p:ℂ,Dᶜ.indicator (K y) p:=by
    apply integral_congr_ae
    filter_upwards [away_axes w] with p off
    have h:=seen_reflect_horizontal x p off
    by_cases H:p∈D
    · have c:conj p∉D:=fun h'=>h.mp h' H
      unfold f;rw [indicator_of_notMem c,indicator_of_notMem (show p∉Dᶜ from fun e=>e H)]
    · have c:conj p∈D:=h.mpr H
      unfold f;rw [indicator_of_mem c,indicator_of_mem (show p∈Dᶜ from H),(kernel_reflections y p).1]
  rw [integral_conjugate,integral_indicator (seen_meas black_meas w).compl] at J
  change (∫p:ℂ,D.indicator (K y) p)=∫p in Dᶜ,K y p at J
  rw [integral_indicator (seen_meas black_meas w)] at J
  change filling black w y=filling blackᶜ w y at J
  rw [complement black_meas w hy] at J
  change 1/2-filling black w y=0
  linarith

theorem axis_vertical(x:ℝ){y:ℝ}(hy:0<y):
    zfield black ⟨0,x⟩ y=0:=by
  let w:ℂ:=⟨0,x⟩
  let D:=seen black w
  let f:=D.indicator (K y)
  have J:(∫p:ℂ,f (-conj p))=∫p:ℂ,Dᶜ.indicator (K y) p:=by
    apply integral_congr_ae
    filter_upwards [away_axes w] with p off
    have h:=seen_reflect_vertical x p off
    by_cases H:p∈D
    · have c:-conj p∉D:=fun h'=>h.mp h' H
      unfold f;rw [indicator_of_notMem c,indicator_of_notMem (show p∉Dᶜ from fun e=>e H)]
    · have c:-conj p∈D:=h.mpr H
      unfold f;rw [indicator_of_mem c,indicator_of_mem (show p∈Dᶜ from H),(kernel_reflections y p).2]
  rw [integral_other_reflect,integral_indicator (seen_meas black_meas w).compl] at J
  change (∫p:ℂ,D.indicator (K y) p)=∫p in Dᶜ,K y p at J
  rw [integral_indicator (seen_meas black_meas w)] at J
  change filling black w y=filling blackᶜ w y at J
  rw [complement black_meas w hy] at J
  change 1/2-filling black w y=0
  linarith

theorem center_z {y:ℝ}(hy:0<y):zfield black 0 y=0:=by
  exact axis_horizontal 0 hy

#print axioms axis_horizontal
#print axioms axis_vertical
end AdS5CFT4.Moduli.LLM.Crossing
