import AdS5CFT4.Protected.ProtectedGaussianEuler

/-! Add one independent finite label block to an existing Gaussian
polynomial algebra. An actual coordinate from the new block has
unit factorial norm and its different labels are orthogonal, even
after arbitrary spectator polynomials in the original coordinates.
This will remove the direct 12 bridge in the selected ring channel. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint gaussian_rename_isometry inner_sum_left inner_sum_right)
open scoped Classical ComplexConjugate
variable {ι κ:Type*}[Fintype ι][Fintype κ]

def oldSlot : MvPolynomial κ ℂ→ₐ[ℂ]MvPolynomial (ι⊕κ) ℂ:=rename Sum.inr

lemma extra_diff_zero(i:ι)(p:MvPolynomial κ ℂ):pderiv (Sum.inl i) (oldSlot p)=0:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [oldSlot]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p j hp=>rw [map_mul,pderiv_mul,hp];simp [oldSlot,rename_X,pderiv_X,Pi.single_apply]

theorem extra_coordinate_pair(i j:ι)(p q:MvPolynomial κ ℂ):
 Gaussian.inner (X (Sum.inl i)*oldSlot p) (X (Sum.inl j)*oldSlot q)=(if i=j then Gaussian.inner p q else 0):=by
 rw [actual_adjoint,pderiv_mul,pderiv_X,extra_diff_zero i q,mul_zero,add_zero]
 by_cases h:i=j
 · subst j
   simp only [Pi.single_apply,eq_self,ite_true,one_mul]
   exact gaussian_rename_isometry (Function.Embedding.inr : κ ↪ ι⊕κ) p q
 · simp [Pi.single_apply,h,Ne.symm h,Gaussian.inner_coeff]

theorem extra_single_pairs(P Q:ι→MvPolynomial κ ℂ):
 Gaussian.inner (∑i:ι,X (Sum.inl i)*oldSlot (P i)) (∑j:ι,X (Sum.inl j)*oldSlot (Q j))=
 ∑i:ι,Gaussian.inner (P i) (Q i):=by
 rw [inner_sum_left]
 simp_rw [inner_sum_right,extra_coordinate_pair]
 apply sum_congr rfl;intro i hi
 rw [sum_eq_single i]
 · simp
 · intro j hj hne;simp [Ne.symm hne]
 · simp

#print axioms extra_single_pairs
end AdS5CFT4.Protected.OneBridge
