import AdS5CFT4.Protected.CenteredMultiSlotAdjoint

/-! The genuine crossed 22pp term with no 12 bridge and one propagator
on every short/long edge 13,14,23,24. Each degree-two short insertion
is the mixed Hermitian-coordinate bilinear 2Tr(A₀†B₀). The two
long polynomials have respective three-slot sums A+C+W and B+D+W.
This permits an actual positive product complex Gaussian realization
even though the Wick graph itself is not bipartite. Retaining the
dagger is essential: the resulting Hessian Gram has the genuine
Hilbert-Schmidt color contraction, not a guessed transpose sign. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset MeasureTheory Matrix
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def sa:Finset (Fin 5):={0,2,4}
def sb:Finset (Fin 5):={1,3,4}
abbrev P5(N:ℕ):=PMulti N (Fin 5)
def centerXi(e:Edge N):P N:=Traceless.project N (X e)

def doubleCrossPair(e f:Edge N)(F:P N):ℂ:=
 Gaussian.inner ((slotTag (0:Fin 5) (centerXi e)*slotTag (2:Fin 5) (centerXi f))*multiSpread sb F)
   ((slotTag (1:Fin 5) (centerXi e)*slotTag (3:Fin 5) (centerXi f))*multiSpread sa F)
def doubleCross22p(F:P N):ℂ:=4*∑e:Edge N,∑f:Edge N,doubleCrossPair e f F

lemma active0:(0:Fin 5)∈sa:=by decide
lemma active2:(2:Fin 5)∈sa:=by decide
lemma active1:(1:Fin 5)∈sb:=by decide
lemma active3:(3:Fin 5)∈sb:=by decide
lemma only_shared(b:Fin 5)(hb:b∈sa)(h:b∈sb):b=4:=by fin_cases b <;>simp_all [sa,sb]

theorem measured_double_cross_pair(e f:Edge N)(F:P N)(H:centerDeriv F=0):
 doubleCrossPair e f F=Gaussian.inner (pderiv f (pderiv e F)) (pderiv f (pderiv e F)):=by
 unfold doubleCrossPair centerXi
 rw [mul_assoc,slot_creation_adj]
 rw [slot_lower_product (0:Fin 5) sa active0 _ _ _ (inactive_two_tags 0 1 3 (by decide) (by decide) _ _),projected_gradient_ground e F H]
 rw [slot_creation_adj,slot_lower_product (2:Fin 5) sa active2 _ _ _ (inactive_two_tags 2 1 3 (by decide) (by decide) _ _),
     projected_gradient_ground f (pderiv e F) (ground_pderiv e F H)]
 rw [←inner_conj,mul_assoc,slot_creation_adj,slot_lower_spread (1:Fin 5) sb active1,projected_gradient_ground e F H]
 rw [slot_creation_adj,slot_lower_spread (3:Fin 5) sb active3,projected_gradient_ground f (pderiv e F) (ground_pderiv e F H)]
 rw [inner_conj,multi_shared_pair sb sa 4 (by decide) (by decide) only_shared]

theorem actual_double_cross_homogeneous{p:ℕ}(F:P N)(H:centerDeriv F=0)(hp:F.IsHomogeneous p)(hd:0<p):
 doubleCross22p F=4*(p:ℂ)*(p-1)*Gaussian.inner F F:=by
 unfold doubleCross22p
 simp_rw [measured_double_cross_pair _ _ F H]
 rw [actual_hessian_sum F hp hd]
 push_cast;ring

#print axioms measured_double_cross_pair
#print axioms actual_double_cross_homogeneous
end AdS5CFT4.Protected.OneBridge
