import AdS5CFT4.Perturbative.QuarticAdjointCycles

/-! # The six unordered pairs of actual four-index permutation classes

The finite computations here involve only permutations of four legs,
independent of the color rank. They are kernel-reduced natural-number
cardinalities, not numeric evaluations at selected values of N.
The resulting polynomial holds for every finite rank.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.QuarticAdjoint
open Finset
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

/-- All injective four-leg permutations preserve their least-cycle representative.
The finite test ranges over all four-leg maps, not just the chosen classes. -/
theorem rep_invariant_all :
    ∀ f : Slot→Slot,(∀ i j,f i=f j→i=j)→∀ a,rep f (f a)=rep f a := by
  decide

theorem p4_injective : ∀ a : Fin 6,∀ i j,p4 a i=p4 a j→i=j := by decide
theorem p31_injective : ∀ a : Fin 8,∀ i j,p31 a i=p31 a j→i=j := by decide
theorem p22_injective : ∀ a : Fin 3,∀ i j,p22 a i=p22 a j→i=j := by decide

theorem nCycles_le (f : Slot→Slot) : nCycles f≤4 := by
  unfold nCycles
  exact (Finset.card_le_univ _).trans_eq (by simp)

def classPair {a b : ℕ} (p : Fin a→Slot→Slot) (q : Fin b→Slot→Slot) (N : ℕ) :=
  ∑ i,∑ j,pairSum (p i) (q j) N

def hist {a b : ℕ} (p : Fin a→Slot→Slot) (q : Fin b→Slot→Slot) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun ij : Fin a×Fin b=>nCycles (p ij.1∘q ij.2)=k)).card

theorem classPair_symmetric {a b : ℕ} (p : Fin a→Slot→Slot) (q : Fin b→Slot→Slot) (N : ℕ) :
    classPair p q N=classPair q p N := by
  unfold classPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  unfold pairSum
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem classPair_polynomial {a b : ℕ} (p : Fin a→Slot→Slot) (q : Fin b→Slot→Slot) (N : ℕ)
    (hp : ∀ i,Function.Injective (p i)) (hq : ∀ j,Function.Injective (q j)) :
    classPair p q N=∑ k : Fin 5, (hist p q k:ℂ)*(N:ℂ)^k.val := by
  have H (i : Fin a) (j : Fin b) := pair_color_power (p i) (q j) N
    (rep_invariant_all _ (fun _ _ h=>hq j (hp i h))) -- composition injection, order adjusted below
  unfold classPair
  simp_rw [H]
  rw [← Fintype.sum_prod_type (fun ij : Fin a×Fin b=>(N:ℂ)^nCycles (p ij.1∘q ij.2))]
  let idx (ij : Fin a×Fin b) : Fin 5 := ⟨nCycles (p ij.1∘q ij.2),by have B:=nCycles_le (p ij.1∘q ij.2);omega⟩
  change (∑ ij,(N:ℂ)^(idx ij).val)=_
  rw [← Fintype.sum_fiberwise' idx (fun k=>(N:ℂ)^k.val)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (Fintype.card {ij : Fin a×Fin b // idx ij=k}:ℂ)*(N:ℂ)^k.val=_
  simp [Fintype.card_subtype,idx,Fin.ext_iff,hist]

-- Counts by cycle number 0,1,2,3,4 of the composite permutation.
theorem hist44 : ∀ k : Fin 5, hist p4 p4 k=(![0,0,30,0,6] : Fin 5→ℕ) k := by decide
theorem hist431 : ∀ k : Fin 5, hist p4 p31 k=(![0,24,0,24,0] : Fin 5→ℕ) k := by decide
theorem hist422 : ∀ k : Fin 5, hist p4 p22 k=(![0,6,0,12,0] : Fin 5→ℕ) k := by decide
theorem hist3131 : ∀ k : Fin 5, hist p31 p31 k=(![0,0,56,0,8] : Fin 5→ℕ) k := by decide
theorem hist3122 : ∀ k : Fin 5, hist p31 p22 k=(![0,0,24,0,0] : Fin 5→ℕ) k := by decide
theorem hist2222 : ∀ k : Fin 5, hist p22 p22 k=(![0,0,6,0,3] : Fin 5→ℕ) k := by decide

theorem class44 (N : ℕ) : classPair p4 p4 N=30*(N:ℂ)^2+6*(N:ℂ)^4 := by
  rw [classPair_polynomial p4 p4 N p4_injective p4_injective]
  simp_rw [hist44]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 0*(N:ℂ)^0+(0*N^1+(30*N^2+(0*N^3+6*N^4)))=_
  ring

theorem class431 (N : ℕ) : classPair p4 p31 N=24*(N:ℂ)+24*(N:ℂ)^3 := by
  rw [classPair_polynomial p4 p31 N p4_injective p31_injective]
  simp_rw [hist431]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 0*(N:ℂ)^0+(24*N^1+(0*N^2+(24*N^3+0*N^4)))=_
  ring

theorem class422 (N : ℕ) : classPair p4 p22 N=6*(N:ℂ)+12*(N:ℂ)^3 := by
  rw [classPair_polynomial p4 p22 N p4_injective p22_injective]
  simp_rw [hist422]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 0*(N:ℂ)^0+(6*N^1+(0*N^2+(12*N^3+0*N^4)))=_
  ring

theorem class3131 (N : ℕ) : classPair p31 p31 N=56*(N:ℂ)^2+8*(N:ℂ)^4 := by
  rw [classPair_polynomial p31 p31 N p31_injective p31_injective]
  simp_rw [hist3131]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 0*(N:ℂ)^0+(0*N^1+(56*N^2+(0*N^3+8*N^4)))=_
  ring

theorem class3122 (N : ℕ) : classPair p31 p22 N=24*(N:ℂ)^2 := by
  rw [classPair_polynomial p31 p22 N p31_injective p22_injective]
  simp_rw [hist3122]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 0*(N:ℂ)^0+(0*N^1+(24*N^2+(0*N^3+0*N^4)))=_
  ring

theorem class2222 (N : ℕ) : classPair p22 p22 N=6*(N:ℂ)^2+3*(N:ℂ)^4 := by
  rw [classPair_polynomial p22 p22 N p22_injective p22_injective]
  simp_rw [hist2222]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 0*(N:ℂ)^0+(0*N^1+(6*N^2+(0*N^3+3*N^4)))=_
  ring

#print axioms classPair_polynomial
#print axioms class44
#print axioms class431
#print axioms class422
#print axioms class3131
#print axioms class3122
#print axioms class2222
end AdS5CFT4.Perturbative.QuarticAdjoint
