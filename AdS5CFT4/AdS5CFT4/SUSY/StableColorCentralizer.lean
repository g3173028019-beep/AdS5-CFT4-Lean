import AdS5CFT4.SUSY.StableColorSeed
/-! For any (even repeated) color tuple there exists an actual
not-necessarily-invertible color matrix mapping each of the
m distinct seed basis colors to the specified tuple. Thus
the distinct column determines a centralizer commuting with
all color matrices, giving the full stable tensor span. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset
open scoped Classical BigOperators

def standardMap {N m:ℕ} (h:m≤N) (y:ColorWord N m) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j=>if ∃k:Fin m,standard h k=j ∧ y k=i then 1 else 0)

lemma standardMap_read {N m:ℕ} (h:m≤N) (y:ColorWord N m) (i:Fin N) (j:Fin m) :
    standardMap h y i (standard h j)=if i=y j then 1 else 0 := by
  unfold standardMap
  change (if ∃k:Fin m,standard h k=standard h j ∧ y k=i then (1:ℂ) else 0)=_
  by_cases H:i=y j
  · rw [if_pos ⟨j,rfl,H.symm⟩,if_pos H]
  · have E:¬∃k:Fin m,standard h k=standard h j ∧ y k=i := by
      rintro ⟨k,K,J⟩
      have B:=standard_injective h K
      subst k
      exact H J.symm
    rw [if_neg E,if_neg H]

theorem map_perm_column {N m:ℕ} (h:m≤N) (x y:ColorWord N m) (π:Equiv.Perm (Fin m)) :
    tensorPower (m:=m) (standardMap h y) x (standard h∘π)=permMatrix π x y := by
  unfold tensorPower permMatrix
  simp only [Matrix.of_apply,Function.comp_apply,standardMap_read]
  by_cases H:x=y∘π
  · subst x
    simp
  · rw [if_neg H]
    have E:∃i,x i≠y (π i) := by
      by_contra! K
      exact H (funext K)
    obtain ⟨i,hi⟩:=E
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma map_seed_column {N m:ℕ} (h:m≤N) (x y:ColorWord N m) :
    tensorPower (m:=m) (standardMap h y) x (standard h)=if x=y then 1 else 0 := by
  simpa [permMatrix] using map_perm_column h x y (Equiv.refl _)

theorem stable_centralizer_span {N m:ℕ} (h:m≤N) (T:ColorTensor N m) (C:centralizesAll T) :
    T=∑π:Equiv.Perm (Fin m),seedCoeff h T π • permMatrix π := by
  ext x y
  calc
    T x y=((T*tensorPower (m:=m) (standardMap h y)):ColorTensor N m) x (standard h) := by
      rw [Matrix.mul_apply]
      simp_rw [map_seed_column]
      simp
    _=((tensorPower (m:=m) (standardMap h y)*T):ColorTensor N m) x (standard h) :=
      congrArg (fun A:ColorTensor N m=>A x (standard h)) (C (standardMap h y))
    _=∑z:ColorWord N m,∑π:Equiv.Perm (Fin m),
       tensorPower (standardMap h y) x z*(seedCoeff h T π*permMatrix π z (standard h)) := by
      rw [Matrix.mul_apply]
      simp_rw [seed_column h T C,mul_sum]
    _=∑π:Equiv.Perm (Fin m),seedCoeff h T π*tensorPower (standardMap h y) x (standard h∘π) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro π _
      rw [sum_eq_single (standard h∘π)]
      · simp [permMatrix,mul_comm]
      · intro z _ H
        simp [permMatrix,H]
      · simp
    _=(∑π:Equiv.Perm (Fin m),seedCoeff h T π • permMatrix π) x y := by
      simp only [map_perm_column,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem stable_seed_coefficients_unique {N m:ℕ} (h:m≤N) (c:Equiv.Perm (Fin m)→ℂ)
    (π:Equiv.Perm (Fin m)) :
    seedCoeff h (∑ρ:Equiv.Perm (Fin m),c ρ • permMatrix ρ) π=c π := by
  simp only [seedCoeff,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_eq_single π]
  · simp [permMatrix]
  · intro ρ _ H
    have E:standard h∘π≠standard h∘ρ:=fun e=>H (seed_perm_inj h e).symm
    simp [permMatrix,E]
  · simp

#print axioms stable_centralizer_span
#print axioms stable_seed_coefficients_unique
end AdS5CFT4.SUSY.StableColor
