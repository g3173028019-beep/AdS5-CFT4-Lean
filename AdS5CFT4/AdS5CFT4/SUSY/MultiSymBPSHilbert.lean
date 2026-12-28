import AdS5CFT4.SUSY.MultiSymHilbert
import AdS5CFT4.SUSY.MultiSymGrandProduct

/-! The finite-color three-scalar commuting branch Hilbert series
as an actual coefficient identity. It is an exact statement about
the reduced diagonal Weyl-invariant polynomial ring, and does not
assert that this ring exhausts interacting quantum Q cohomology. -/
namespace AdS5CFT4.SUSY.MultiSym
theorem measured_grand_Hilbert(N:ℕ)(m:Grade):
 (grand N m).coeff (targetExp N m)=Module.finrank ℂ (gradedInvariants N m):=by
 rw [grand_coefficient,Hilbert_coefficient]
#print axioms measured_grand_Hilbert
end AdS5CFT4.SUSY.MultiSym
