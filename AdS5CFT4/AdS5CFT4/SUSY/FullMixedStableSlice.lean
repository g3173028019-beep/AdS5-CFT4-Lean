import AdS5CFT4.SUSY.FullMixedStableGraph
import AdS5CFT4.SUSY.FullMixedWordOccupations
/-! The actual occupation mask reads exactly the clean
distinct-color words over an embedded stable set of colors,
with a specified trace permutation sign. Both bosonic powers
and fermionic exterior occupations are measured in Fock. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Equiv.Perm Finset
open scoped Classical BigOperators

def stableMask {K L N m:ℕ}(h:m≤N)(s:ℤˣ):Op K L N:=
  basisMask (fun o f=>signedSlice h s (basisCount o f))

theorem stable_mask_word {K L N m:ℕ}(h:m≤N)(s:ℤˣ)(a:Fin m→Label K L)
    (π:Equiv.Perm (Fin m))(c:Fin m→Fin N):
    stableMask h s (wordState (List.ofFn (colorWord a π c)))=
      if stableColor h c∧sign π=s then wordState (List.ofFn (colorWord a π c)) else 0 :=by
  unfold stableMask
  rw [mask_word]
  simp only [signedSlice_word]

def fixedColorEmb {m N:ℕ}(h:m≤N):(Equiv.Perm (Fin m))↪(Fin m→Fin N) where
  toFun:=fixedColors h
  inj' :=by
    intro σ τ E
    apply Equiv.ext
    intro i
    exact Fin.castLE_injective h (congrFun E i)

theorem stable_sum {W:Type*}[AddCommMonoid W]{m N:ℕ}(h:m≤N)(f:(Fin m→Fin N)→W):
    (∑c:Fin m→Fin N,if stableColor h c then f c else 0)=∑τ:Equiv.Perm (Fin m),f (fixedColors h τ):=by
  classical
  have E:univ.filter (stableColor h)=(univ:Finset (Equiv.Perm (Fin m))).map (fixedColorEmb h):=by
    ext c
    simp [stableColor,fixedColorEmb]
    constructor <;>rintro ⟨τ,T⟩ <;>exact ⟨τ,T.symm⟩
  rw [←sum_filter,E,sum_map]
  rfl

theorem actual_slice_trace {K L N m:ℕ}(h:m+2≤N)(s:ℤˣ)(a:Fin (m+2)→Label K L)
    (π:Equiv.Perm (Fin (m+2))):
    stableMask h s (offDiag (suPermTrace (N:=N) a π))=
        if (∀i,π i≠i)∧sign π=s then
          ∑τ:Equiv.Perm (Fin (m+2)),wordState (List.ofFn (colorWord a π (fixedColors h τ)))
        else 0:=by
  rw [off_su_trace,map_sum]
  simp_rw [apply_ite, map_zero, stable_mask_word]
  by_cases D:(∀i,π i≠i)∧sign π=s
  · rw [if_pos D,←stable_sum h (fun c:Fin (m+2)→Fin N=>wordState (List.ofFn (colorWord a π c)))]
    apply sum_congr rfl
    intro c _
    by_cases C:stableColor h c
    · obtain ⟨τ,rfl⟩:=C
      have T:cleanGraph π (fixedColors h τ):=(fixed_clean h π τ).mpr D.1
      simp [T,D.2,stableColor]
    · simp [C]
  · rw [if_neg D]
    apply sum_eq_zero
    intro c _
    by_cases C:stableColor h c
    · obtain ⟨τ,rfl⟩:=C
      by_cases P:∀i,π i≠i
      · have B:sign π≠s:=fun E=>D ⟨P,E⟩
        simp [B]
      · have T:¬cleanGraph π (fixedColors h τ):=fun E=>P ((fixed_clean h π τ).mp E)
        simp [T]
    · simp [C]

#print axioms stable_mask_word
#print axioms actual_slice_trace
end AdS5CFT4.SUSY.FullMixed
