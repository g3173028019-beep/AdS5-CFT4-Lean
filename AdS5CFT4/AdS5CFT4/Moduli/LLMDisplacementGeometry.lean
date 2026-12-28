import AdS5CFT4.Moduli.LLMHalfPlaneMetric
import AdS5CFT4.Moduli.LLMDisplacementGaussian
/-! Genuine Cartesian translation of the original LLM scalar and
one-form kernels, and of their induced ten-dimensional metric.
These fields are expressed in displacement integration coordinates
with actual Lebesgue measure, so translating both boundary region
and observation point literally leaves the integration set unchanged. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Displacement
open Real MeasureTheory Set
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Penrose
open HalfPlane

def translated(D:Set ℂ)(a:ℂ):Set ℂ:={z|z-a∈D}
theorem translated_image(D:Set ℂ)(a:ℂ):translated D a=(fun z:ℂ=>z+a) '' D:=by
  ext z
  change z-a∈D ↔ ∃w∈D,w+a=z
  constructor
  · intro h;exact ⟨z-a,h,sub_add_cancel z a⟩
  · rintro ⟨w,h,rfl⟩;simpa using h

theorem translated_meas {D:Set ℂ}(dm:MeasurableSet D)(a:ℂ):MeasurableSet (translated D a):=
  dm.preimage (continuous_id.sub continuous_const).measurable
theorem translated_seen(D:Set ℂ)(a w:ℂ):seen (translated D a) (w+a)=seen D w:=by
  ext z
  change w+a-z-a∈D ↔ w-z∈D
  rw [show w+a-z-a=w-z by ring]

theorem translated_fields(D:Set ℂ)(a w:ℂ)(y:ℝ):
    zfield (translated D a) (w+a) y=zfield D w y ∧
    fieldX (translated D a) (w+a) y=fieldX D w y ∧
    fieldY (translated D a) (w+a) y=fieldY D w y:=by
  unfold zfield filling fieldX fieldY
  simp only [translated_seen,eq_self,and_self]

def geometricPair(D:Set ℂ)(w:ℂ)(y:ℝ)
    (t x₁ x₂ dy T X₁ X₂ DY:ℝ)(u v U V:Four):ℝ:=
  metricPair y (zfield D w y) (fieldX D w y) (fieldY D w y)
    t x₁ x₂ dy T X₁ X₂ DY u v U V
theorem actual_translation_jet(a:ℂ)(x z:ℝ→ℝ){r p q:ℝ}
    (X:HasDerivAt x p r)(Z:HasDerivAt z q r):
    HasDerivAt (fun s=>x s+a.re) p r ∧ HasDerivAt (fun s=>z s+a.im) q r:=
  ⟨X.add_const a.re,Z.add_const a.im⟩
theorem geometric_translation(D:Set ℂ)(a w:ℂ)(y:ℝ)
    (t x₁ x₂ dy T X₁ X₂ DY:ℝ)(u v U V:Four):
    geometricPair (translated D a) (w+a) y t x₁ x₂ dy T X₁ X₂ DY u v U V=
    geometricPair D w y t x₁ x₂ dy T X₁ X₂ DY u v U V:=by
  have H:=translated_fields D a w y
  unfold geometricPair
  rw [H.1,H.2.1,H.2.2]

/-- The same literal Poisson/one-form transform applies to a soft
boundary density. Exact finite-N displaced Husimi sources also
give the same translated field readout, without interpreting a
soft density as an exact smooth black/white quantum geometry. -/
def softZ(q:ℂ→ℝ)(w:ℂ)(y:ℝ):ℝ:=1/2-∫p:ℂ,K y p*q (w-p)
def softX(q:ℂ→ℝ)(w:ℂ)(y:ℝ):ℝ:=∫p:ℂ,VX p.re p.im y*q (w-p)
def softY(q:ℂ→ℝ)(w:ℂ)(y:ℝ):ℝ:=∫p:ℂ,VY p.re p.im y*q (w-p)
theorem soft_shift(q:ℂ→ℝ)(a w:ℂ)(y:ℝ):
    softZ (fun x=>q (x-a)) (w+a) y=softZ q w y ∧
    softX (fun x=>q (x-a)) (w+a) y=softX q w y ∧
    softY (fun x=>q (x-a)) (w+a) y=softY q w y:=by
  have E(p:ℂ):w+a-p-a=w-p:=by ring
  simp_rw [softZ,softX,softY,E]
  trivial

theorem displaced_filled_fields(N:ℕ)(a w:ℂ)(y:ℝ):
    softZ (shiftedHusimi a (Finset.range N)) (w+a) y=softZ (coherentFill (Finset.range N)) w y ∧
    softX (shiftedHusimi a (Finset.range N)) (w+a) y=softX (coherentFill (Finset.range N)) w y ∧
    softY (shiftedHusimi a (Finset.range N)) (w+a) y=softY (coherentFill (Finset.range N)) w y:=by
  rw [show shiftedHusimi a (Finset.range N)=fun z=>coherentFill (Finset.range N) (z-a)
    by funext z;exact exact_husimi_translation a _ z]
  exact soft_shift _ a w y

#print axioms geometric_translation
#print axioms displaced_filled_fields
end AdS5CFT4.Moduli.LLM.Displacement
