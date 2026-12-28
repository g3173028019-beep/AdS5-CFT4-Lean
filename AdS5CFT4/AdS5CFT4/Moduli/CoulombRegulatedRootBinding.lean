import AdS5CFT4.Moduli.CoulombBlockOperators
/-! Original finite-color root block, with arbitrary spacetime-dependent
central commuting scalar functions in a common compact connection.
The algebraic signs are fixed before a finite compression is chosen. -/
namespace AdS5CFT4.Moduli.RegulatedW
open Gauge CoulombBlock Matrix Finset
open scoped BigOperators
variable {R:Type*}[CommRing R]{N M:ℕ}
theorem actual_root_common_kernel(p:Chart R)(A:Bosons N R)(B:Bosons M R)
 (ι:R)(hι:ι^2= -1)(a b:ScalarLabel→R)
 (ha:∀I,A (.inr I)=(ι*a I) • (1:Colour N R))
 (hb:∀I,B (.inr I)=(ι*b I) • (1:Colour M R))(Z:Rect N M R):
 -rectLap p A B Z=-(∑μ:Space,rectCoupled p A B (.inl μ) (rectCoupled p A B (.inl μ) Z))+
   (∑I:ScalarLabel,(a I-b I)^2) • Z:=by
 unfold rectLap
 rw [Fintype.sum_sum_type]
 have H(I:ScalarLabel):rectCoupled p A B (.inr I) (rectCoupled p A B (.inr I) Z)=
    -((a I-b I)^2 • Z):=by
  rw [central_charge A B I _ _ (ha I) (hb I)]
  rw [show (ι*a I-ι*b I)^2= -((a I-b I)^2) by
    calc
     _=ι^2*(a I-b I)^2:=by ring
     _=_:=by rw [hι,neg_one_mul],neg_smul]
 simp only [H,Finset.sum_neg_distrib,neg_add,neg_neg,Finset.sum_smul]
lemma rect_field_flip(p:Chart R)(A:Bosons N R)(B:Bosons M R)(i j:Label)(Z:Rect N M R):
 rectAdj (tensor p A i j) (tensor p B i j) Z=
  -(rectAdj (tensor p A j i) (tensor p B j i) Z):=by
 rw [tensor_skew p A j i,tensor_skew p B j i]
 unfold rectAdj
 simp [neg_mul,mul_neg,neg_sub,sub_eq_add_neg,add_comm]
theorem actual_vector_negative(p:Chart R)(A:Bosons N R)(B:Bosons M R)(Z:Label→Rect N M R)(j:Label):
 -rectSpinBox p A B Z j=
  -rectLap p A B (Z j)-
    2 • (∑i,rectAdj (tensor p A j i) (tensor p B j i) (Z i)):=by
 unfold rectSpinBox rectLap
 rw [Finset.sum_sub_distrib,neg_sub]
 have H: (∑i,2 • rectAdj (tensor p A i j) (tensor p B i j) (Z i))=
   -(2 • (∑i,rectAdj (tensor p A j i) (tensor p B j i) (Z i))):=by
  rw [Finset.smul_sum]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [rect_field_flip p A B i j,smul_neg]
 rw [H]
 abel
#print axioms actual_root_common_kernel
#print axioms actual_vector_negative
end AdS5CFT4.Moduli.RegulatedW
