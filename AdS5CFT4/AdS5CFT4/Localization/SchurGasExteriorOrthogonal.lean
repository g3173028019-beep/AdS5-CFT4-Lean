import AdS5CFT4.Localization.SchurGasExterior
/-! Pauli obstruction and true orthogonality for distinct exterior
mode shifts, on the original infinite integer lattice. A shift
cannot cycle around this lattice: the lowest occupied mode whose
shift choices differ witnesses a missing orbital unless the other
wave already has a collision. -/
noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas

theorem missing_exterior{n:ℕ}{a:Fin n→ℤ}(A:Function.Injective a)
    {S T:Finset (Fin n)}{i:Fin n}(hS:i∈S)(hT:i∉T)
    (H:∀j:Fin n,a j<a i→(j∈S↔j∈T))
    (B:Function.Injective (shiftSet a T)):
    ∀j,shiftSet a T i≠shiftSet a S j:=by
  intro j J
  have E:shiftSet a T i=a i:=by simp [shiftSet,hT]
  rw [E] at J
  by_cases M:j∈S
  · have E':a j+1=a i:=by simpa [shiftSet,M] using J.symm
    have K:j∈T :=(H j (by omega)).mp M
    have F:shiftSet a T j=shiftSet a T i:=by simp [shiftSet,K,hT,E']
    have R:j=i:=B F
    subst j
    omega
  · have F:a j=a i:=by simpa [shiftSet,M] using J.symm
    have R:j=i:=A F
    subst j
    exact M hS

theorem exterior_mixed_zero{n:ℕ}{a:Fin n→ℤ}(A:Function.Injective a)
    {S T:Finset (Fin n)}(E:S≠T):
    (∫x,slater (shiftSet a S) x*conj (slater (shiftSet a T) x) ∂angles n)=0:=by
  classical
  by_cases HS:Function.Injective (shiftSet a S)
  · by_cases HT:Function.Injective (shiftSet a T)
    · let D:Finset (Fin n):=univ.filter (fun i=>¬(i∈S↔i∈T))
      have hD:D.Nonempty:=by
        by_contra F
        apply E
        ext i
        by_contra H
        exact F ⟨i,mem_filter.mpr ⟨mem_univ i,H⟩⟩
      obtain ⟨i,hi,min_i⟩:=D.exists_min_image a hD
      have diff:¬(i∈S↔i∈T):=(mem_filter.mp hi).2
      have min_eq:∀j:Fin n,a j<a i→(j∈S↔j∈T):=by
        intro j h
        by_contra K
        have J:=min_i j (mem_filter.mpr ⟨mem_univ _,K⟩)
        omega
      by_cases IS:i∈S
      · have IT:i∉T:=by tauto
        have P:=missing_exterior A IS IT min_eq HT
        -- Missing orbital on the second wave; conjugate the
        -- opposite-order actual measured product.
        have Z:(∫x,slater (shiftSet a T) x*conj (slater (shiftSet a S) x) ∂angles n)=0:=by
          rw [actual_mixed,missing_orbital _ _ i P,mul_zero]
        have Z' := congrArg conj Z
        simpa only [←integral_conj,map_mul,conj_conj,mul_comm,map_zero] using Z'
      · have IT:i∈T:=by tauto
        have P:=missing_exterior A IT IS (fun j h=>(min_eq j h).symm) HS
        rw [actual_mixed,missing_orbital _ _ i P,mul_zero]
    · simp only [slater_absent _ HT,map_zero,mul_zero,integral_zero]
  · simp only [slater_absent _ HS,zero_mul,integral_zero]

def exteriorCount{n:ℕ}(a:Fin n→ℤ)(k:ℕ):ℕ:=
    (((univ:Finset (Fin n)).powersetCard k).filter
      (fun S=>Function.Injective (shiftSet a S))).card

theorem exterior_norm{n:ℕ}{a:Fin n→ℤ}(A:Function.Injective a)(k:ℕ):
    (∫x,(exterior k x*slater a x)*conj (exterior k x*slater a x) ∂angles n)=
      (n.factorial:ℂ)*(exteriorCount a k:ℂ):=by
  classical
  simp only [actual_exterior_shift,map_sum,sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun S _=>integrable_finsetSum _ (fun T _=>mixed_i _ _))]
  simp_rw [integral_finsetSum _ (fun T _=>mixed_i _ _)]
  have E:∀S∈(univ:Finset (Fin n)).powersetCard k,
      (∑T∈(univ:Finset (Fin n)).powersetCard k,
        ∫x,slater (shiftSet a S) x*conj (slater (shiftSet a T) x) ∂angles n)=
      if Function.Injective (shiftSet a S) then (n.factorial:ℂ) else 0:=by
    intro S SS
    rw [sum_eq_single_of_mem S SS]
    · rw [actual_mixed,self_overlap]
      split <;>simp
    · intro T _ Tne
      exact exterior_mixed_zero A Tne.symm
  rw [Finset.sum_comm,sum_congr rfl E,←sum_filter]
  simp [exteriorCount,nsmul_eq_mul,mul_comm]

#print axioms exterior_mixed_zero
#print axioms exterior_norm
end AdS5CFT4.Localization.SchurGas
