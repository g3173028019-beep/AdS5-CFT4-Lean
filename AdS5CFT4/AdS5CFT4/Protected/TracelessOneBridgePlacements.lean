import AdS5CFT4.Protected.TracelessOneBridgeDictionary

/-! Literal short trace placement sums in the centered three-matrix
correlator. Its long trace is the actual power of the sum of the two
centered fields, hence contains their noncommuting flavor placements
before the Gaussian projection. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix Finset MeasureTheory
open scoped ComplexConjugate Classical

def centeredPlacements{N:ℕ}(r q:ℕ)(w:Joint N):ℂ:=
 conj (Matrix.trace ((centeredFlavor w.1 false+centeredFlavor w.1 true)^(r+q)))*
 (∑a∈range (r+1),Matrix.trace ((centeredFlavor w.1 false)^a*tracelessPart (readMatrix N w.2)*(centeredFlavor w.1 false)^(r-a)))*
 (∑a∈range (q+1),Matrix.trace ((centeredFlavor w.1 true)^a*(tracelessPart (readMatrix N w.2))ᴴ*(centeredFlavor w.1 true)^(q-a)))

lemma actual_centered_placements{N:ℕ}(r q:ℕ)(w:Joint N):
 centeredPlacements r q w=((r:ℂ)+1)*((q:ℂ)+1)*centeredDensity r q w:=by
 unfold centeredPlacements
 rw [short_placement,short_placement]
 unfold centeredDensity centeredShortL centeredShortR
 ring

theorem centered_placement_L1(N r q:ℕ):Integrable (centeredPlacements (N:=N) r q) (jointLaw N):=by
 rw [funext (actual_centered_placements (N:=N) r q)]
 exact (centered_L1 N r q).const_mul _

theorem measured_Su_placements(N r q:ℕ):
 (∫w,centeredPlacements (N:=N) r q w ∂jointLaw N)=measuredSU N r q:=by
 simp_rw [actual_centered_placements]
 rw [integral_const_mul]
 rfl

#print axioms measured_Su_placements
end AdS5CFT4.Protected.OneBridge
