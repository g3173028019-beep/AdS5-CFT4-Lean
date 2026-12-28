import AdS5CFT4.Protected.CenteredLinearSlotAdjoint

/-! The true four-edge ring term in 22pp (one 12 propagator,
one each 13/24 and p−1 on 34). The mixed quadratic short operator
is twice the literal trace of the direct-bridge matrix times its
other centered field. The direct bridge is an independent Gaussian
label block. After its exact measured contraction the remaining
ring is the full measured gradient norm of the long polynomial.
This is valid for arbitrary positive homogeneous charge p and
center-independent long polynomial in the original Gaussian Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset MeasureTheory Matrix
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}

abbrev RingLabels(N:ℕ):=Edge N⊕(Fin 3×Edge N)
abbrev RingPoly(N:ℕ):=MvPolynomial (RingLabels N) ℂ

def ringPolynomial(a b:Fin 3)(F:P N):RingPoly N:=
 C (2:ℂ)*∑e:Edge N,X (Sum.inl e)*oldSlot (tag a (Traceless.project N (X e))*spread b F)
def ring224p(F:P N):ℂ:=Gaussian.inner (ringPolynomial 0 1 F) (ringPolynomial 1 0 F)

theorem actual_ring_measure(F:P N)(H:centerDeriv F=0):
 ring224p F=4*∑e:Edge N,Gaussian.inner (pderiv e F) (pderiv e F):=by
 unfold ring224p ringPolynomial
 rw [inner_scalarL,inner_scalarR,extra_single_pairs]
 simp_rw [ring_slot_pair _ F H]
 norm_num [map_ofNat]
 ring

theorem actual_ring_homogeneous{p:ℕ}(F:P N)(H:centerDeriv F=0)(hp:F.IsHomogeneous p):
 ring224p F=4*(p:ℂ)*Gaussian.inner F F:=by rw [actual_ring_measure F H,actual_gradient_sum F hp];ring

/-- Read the independent direct bridge as the transpose of its
coordinate array. This is only a permutation of its Gaussian
labels and makes the matrix trace orientation literal on both shorts. -/
def directBridge(z:RingLabels N→ℂ):Mat N:=fun i j=>z (Sum.inl (j,i))
def ringFlavor(z:RingLabels N→ℂ)(a:Fin 3):Mat N:=fun i j=>z (Sum.inr (a,(i,j)))

lemma ring_literal(a b:Fin 3)(F:P N)(z:RingLabels N→ℂ):
 eval z (ringPolynomial a b F)=2*Matrix.trace (directBridge z*tracelessPart (ringFlavor z a))*
 eval (fun e=>z (Sum.inr (b,e))+z (Sum.inr (2,e))) F:=by
 unfold ringPolynomial
 simp only [map_mul,eval_C,map_sum,eval_X,oldSlot,eval_rename,eval_tag,eval_spread]
 have E(e:Edge N):eval (fun j=>z (Sum.inr (a,j))) (Traceless.project N (X e))=(tracelessPart (ringFlavor z a)) e.1 e.2:=by
  rcases e with ⟨i,j⟩
  exact congrArg (fun A:Mat N=>A i j) (eval_tMat (fun e=>z (Sum.inr (a,e))))
 simp only [Function.comp_def,E,←mul_assoc,←sum_mul]
 congr 2
 rw [Fintype.sum_prod_type]
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,directBridge]
 rw [sum_comm]

#print axioms actual_ring_measure
#print axioms actual_ring_homogeneous
#print axioms ring_literal
end AdS5CFT4.Protected.OneBridge
