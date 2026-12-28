import AdS5CFT4.Protected.S5AngularContactSewing

/-! The sewn finite angular contact contains exactly the true primitive
finite-N CFT metric on retained positive-degree layers. Degrees zero
and one and the tail above the allowed cutoff are explicit leftover
angular channels. They are not discarded or renamed an absent full
CFT state. No dynamical exchange coefficients are replaced by unity.
-/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive.AngularSewing
open MvPolynomial Finset MeasureTheory RoundFive KK.Polarization S5Packet
open scoped Classical ComplexConjugate

def familyH{M:ℕ}(A:ℕ→P)(VA:Valid M A)(k:ℕ):S5Spectral.Harmonic k:=
 ⟨⟨A (k+2),(VA.1 (k+2)).1⟩,Subtype.ext (VA.1 (k+2)).2⟩

def sewnCFT(N K:ℕ){M:ℕ}(A:ℕ→P)(VA:Valid M A):Poly (Axis×(Fin N×Fin N)):=
 ∑k∈range K,actualSPO N k (familyH A VA k)

theorem actual_cft_sew(N K M:ℕ)(hN:K+1≤N)(A B:ℕ→P)(VA:Valid M A)(VB:Valid M B):
 Gaussian.inner (sewnCFT N K A VA) (sewnCFT N K B VB)=∑k∈range K,angularInner (A (k+2)) (B (k+2)):=by
 unfold sewnCFT
 simp_rw [Perturbative.BargmannTransport.inner_sum_left,Perturbative.BargmannTransport.inner_sum_right]
 apply sum_congr rfl;intro i hi
 rw [sum_eq_single i]
 · have H:i+2≤N:=by have:=mem_range.mp hi;omega
   rw [finite_rank_harmonic_isometry H]
   rfl
 · intro j hj h
   exact distinct_actualSPO N i j (Ne.symm h) _ _
 · intro z;exact (z hi).elim

lemma split_charge_sum(K L:ℕ)(f:ℕ→ℂ):
 (∑j∈range (K+L+2),f j)=f 0+f 1+(∑j∈range K,f (j+2))+(∑j∈range L,f (j+K+2)):=by
 rw [show K+L+2=(2+K)+L by omega,sum_range_add,sum_range_add]
 simp only [sum_range_succ,range_zero,sum_empty,zero_add]
 have E:(∑x∈range L,f (2+K+x))=∑x∈range L,f (x+K+2):=by
  apply sum_congr rfl;intro j hj;congr 1;omega
 have H:(∑x∈range K,f (2+x))=∑x∈range K,f (x+2):=by
  apply sum_congr rfl;intro j hj;congr 1;omega
 rw [E,H]

theorem exact_cutoff_remainder(N K L:ℕ)(hN:K+1≤N)(A B:ℕ→P)(F G:P)
 (VA:Valid (K+L+1) A)(VB:Valid (K+L+1) B)(RA:Reads (K+L+1) A F)(RB:Reads (K+L+1) B G):
 angularInner F G=angularInner (A 0) (B 0)+angularInner (A 1) (B 1)+
 Gaussian.inner (sewnCFT N K A VA) (sewnCFT N K B VB)+
 ∑j∈range L,angularInner (A (j+K+2)) (B (j+K+2)):=by
 rw [contact_sewing _ _ _ _ _ VA VB RA RB,show K+L+1+1=K+L+2 by omega,split_charge_sum,actual_cft_sew N K _ hN]

#print axioms actual_cft_sew
#print axioms exact_cutoff_remainder
end AdS5CFT4.Protected.RoundFive.AngularSewing
