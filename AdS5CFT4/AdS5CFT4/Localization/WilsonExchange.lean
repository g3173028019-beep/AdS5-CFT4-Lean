import AdS5CFT4.Localization.ExteriorWilson

/-! # Direct and exchange channels of two circle insertions
Only the identity and the transposition of the two marked coordinates
survive Hermite orthogonality in the actual double determinant integral.
The relative sign of the exchange channel is its permutation sign. -/
open Finset Matrix
open scoped BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.WilsonExchange
open ExteriorWilson

def mark {N : ℕ} (j k : Fin N) (s t : ℝ) := singleSource j s+singleSource k t

def pairSource {N : ℕ} (p q : Equiv.Perm (Fin N)) (h : cartan N) :=
  eps p*eps q*∏ i,occupied N (h i) (p i) (q i)

theorem source_orbits {N : ℕ} (h : cartan N) : sourceIntegral h=normProduct N*
    ∑ p : Equiv.Perm (Fin N),∑ q : Equiv.Perm (Fin N), pairSource p q h := by
  rw [sourceIntegral_hermite_formula,mul_sum]
  apply sum_congr rfl;intro p _
  rw [mul_sum];apply sum_congr rfl;intro q _
  have he := Equiv.prod_comp p (fun i : Fin N ↦ (i.val.factorial:ℝ))
  change (∏ i,((p i).val.factorial:ℝ))=normProduct N at he
  rw [←he,pairSource]
  simp only [occupied_apply,prod_div_distrib]
  have hn := (normProduct_pos N).ne'
  rw [he]
  field_simp [hn]

theorem occupied_zero (N : ℕ) (i j : Fin N) :
    occupied N 0 i j=if i=j then 1 else 0 := by
  rw [occupied_apply,hermiteGram_zero_source]
  by_cases eq : i=j
  · subst j;simp [Nat.factorial_ne_zero]
  · simp [eq,Fin.val_ne_of_ne eq]

def swapPartner {N : ℕ} (p : Equiv.Perm (Fin N)) (j k : Fin N) := p*Equiv.swap j k

private theorem two_support {N : ℕ} {j k : Fin N} (hjk : j≠k) (p q : Equiv.Perm (Fin N))
    (outside : ∀ i,i≠j → i≠k → q i=p i) : q=p ∨ q=swapPartner p j k := by
  have two (i : Fin N) (hi : i=j ∨ i=k) : q i=p j ∨ q i=p k := by
    let b := p.symm (q i)
    have h : p b=q i := p.apply_symm_apply _
    by_cases h₁ : b=j
    · exact Or.inl (h.symm.trans (congrArg p h₁))
    by_cases h₂ : b=k
    · exact Or.inr (h.symm.trans (congrArg p h₂))
    have hb : b=i := q.injective ((outside b h₁ h₂).trans h)
    rcases hi with rfl|rfl <;> contradiction
  rcases two j (Or.inl rfl) with hj|hj
  · left;apply Equiv.ext;intro i
    rcases eq_or_ne i j with rfl|hnj
    · exact hj
    rcases eq_or_ne i k with hi|hnk
    · subst i;rcases two k (Or.inr rfl) with h|h
      · exact (hjk (q.injective (hj.trans h.symm))).elim
      · exact h
    · exact outside i hnj hnk
  · right;apply Equiv.ext;intro i
    simp only [swapPartner,Equiv.Perm.mul_apply]
    rcases eq_or_ne i j with rfl|hnj
    · simpa using hj
    rcases eq_or_ne i k with hi|hnk
    · subst i;rcases two k (Or.inr rfl) with h|h
      · simpa using h
      · exact (hjk (q.injective (hj.trans h.symm))).elim
    · rw [Equiv.swap_apply_of_ne_of_ne hnj hnk];exact outside i hnj hnk

private theorem row_vanish {N : ℕ} {j k : Fin N} (hjk : j≠k) (p q : Equiv.Perm (Fin N))
    (s t : ℝ) (h0 : q≠p) (h1 : q≠swapPartner p j k) :
    pairSource p q (mark j k s t)=0 := by
  have H : ∃ i, i≠j ∧ i≠k ∧ q i≠p i := by
    by_contra! bad
    exact (two_support hjk p q bad).elim h0 h1
  obtain ⟨i,ij,ik,iq⟩ := H
  unfold pairSource
  rw [prod_eq_zero (mem_univ i) (by simp [mark,singleSource,ij,ik,occupied_zero,Ne.symm iq]),mul_zero]

private theorem only_pair {N : ℕ} {j k : Fin N} (jk : j≠k) (f : Fin N → ℝ)
    (h : ∀ i,i≠j → i≠k → f i=1) : ∏ i,f i=f j*f k := by
  have e := Finset.prod_subset (s₁:=({j,k}:Finset (Fin N))) (s₂:=univ) (subset_univ _) (f:=f) (by
    intro i _ hi;simp only [mem_insert,mem_singleton,not_or] at hi;exact h i hi.1 hi.2)
  simpa [jk] using e.symm

private theorem sign_sq {N : ℕ} (p : Equiv.Perm (Fin N)) : eps p*eps p=1 := by
  exact_mod_cast Int.isUnit_mul_self p.sign.isUnit

theorem row_two {N : ℕ} {j k : Fin N} (jk : j≠k) (p : Equiv.Perm (Fin N)) (s t : ℝ) :
    ∑ q : Equiv.Perm (Fin N),pairSource p q (mark j k s t)=
      occupied N s (p j) (p j)*occupied N t (p k) (p k)-
      occupied N s (p j) (p k)*occupied N t (p k) (p j) := by
  have ne : p≠swapPartner p j k := by
    intro eq
    have h:=congrArg (fun q : Equiv.Perm (Fin N) ↦ q j) eq
    exact jk (p.injective (by simpa [swapPartner] using h))
  rw [←Finset.sum_subset (s₁:=({p,swapPartner p j k}:Finset _)) (s₂:=univ)
    (subset_univ _) (by
      intro q _ hq;simp only [mem_insert,mem_singleton,not_or] at hq
      exact row_vanish jk p q s t hq.1 hq.2)]
  rw [Finset.sum_pair ne]
  simp only [pairSource,sign_sq,one_mul]
  rw [only_pair jk _ (by intro i ij ik;simp [mark,singleSource,ij,ik,occupied_zero])]
  rw [only_pair jk _ (by intro i ij ik;simp [mark,singleSource,ij,ik,occupied_zero,swapPartner,
    Equiv.swap_apply_of_ne_of_ne ij ik])]
  have hs : eps (swapPartner p j k)= -eps p := by
    simp [eps,swapPartner,Equiv.Perm.sign_swap jk]
  rw [hs,mul_neg,sign_sq]
  simp [swapPartner,mark,singleSource,jk,Ne.symm jk,sub_eq_add_neg]

#print axioms row_two
end AdS5CFT4.Localization.WilsonExchange
