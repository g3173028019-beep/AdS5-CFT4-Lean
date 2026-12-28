import AdS5CFT4.Localization.SchurGasExteriorOrthogonal
/-! Real constraint on a k-column shift: an occupied orbital may
shift into its occupied successor precisely if that successor also
shifts. This is the exact finite Pauli condition, not independent
fundamental exits. In a dilute occupation with no adjacent
integers all choose(N,k) shifts are allowed. -/
noncomputable section
open Finset
open scoped Classical
namespace AdS5CFT4.Localization.SchurGas
variable {n:ℕ}

theorem exterior_pauli{a:Fin n→ℤ}(A:Function.Injective a)(S:Finset (Fin n)):
    Function.Injective (shiftSet a S) ↔
      ∀i∈S,∀j:Fin n,j∉S→a i+1≠a j:=by
  constructor
  · intro H i hi j hj E
    have eq:shiftSet a S i=shiftSet a S j:=by simp [shiftSet,hi,hj,E]
    rw [H eq] at hi
    exact hj hi
  · intro H i j E
    by_cases hi:i∈S <;>by_cases hj:j∈S
    · exact A (by simpa [shiftSet,hi,hj] using E)
    · exact (H i hi j hj (by simpa [shiftSet,hi,hj] using E)).elim
    · exact (H j hj i hi (by simpa [shiftSet,hi,hj] using E.symm)).elim
    · exact A (by simpa [shiftSet,hi,hj] using E)

theorem dilute_count{a:Fin n→ℤ}(A:Function.Injective a)
    (H:∀i j:Fin n,a i+1≠a j)(k:ℕ):exteriorCount a k=n.choose k:=by
  unfold exteriorCount
  have T : ∀S:Finset (Fin n),Function.Injective (shiftSet a S):=
    fun S=>(exterior_pauli A S).mpr (fun i _ j _=>H i j)
  simp [T]

theorem top_count{a:Fin n→ℤ}(A:Function.Injective a):exteriorCount a n=1:=by
  unfold exteriorCount
  have P:Function.Injective (shiftSet a univ):=by
    intro i j E
    apply A
    simpa [shiftSet] using E
  rw [show (univ:Finset (Fin n)).powersetCard n={univ} by
    simpa using (Finset.powersetCard_self (univ:Finset (Fin n)))]
  rw [Finset.filter_singleton,if_pos P,Finset.card_singleton]

theorem bottom_count{a:Fin n→ℤ}(A:Function.Injective a):exteriorCount a 0=1:=by
  unfold exteriorCount
  have P:Function.Injective (shiftSet a ∅):=by
    intro i j E
    apply A
    simpa [shiftSet] using E
  rw [Finset.powersetCard_zero,Finset.filter_singleton,if_pos P,Finset.card_singleton]

#print axioms exterior_pauli
#print axioms dilute_count
#print axioms top_count
end AdS5CFT4.Localization.SchurGas
