import Mathlib
/-! # Actual scalar derivative modes under a lens holonomy
The source arXiv:1307.4381v2 §2.2 counts the two derivative
occupations (a,b) with charge a−b=m mod r. The positive and negative
charge branches are actual disjoint lattice parameterizations,
including m=0 (the negative branch then starts at r, not zero).
-/
noncomputable section
namespace AdS5CFT4.Localization.LensHolonomy
def Modes(r m:ℕ):Type:={ab:ℕ×ℕ // (m:ℤ) ≡ (ab.1:ℤ)-ab.2 [ZMOD (r:ℤ)]}
def modeMap{r m:ℕ}(M:m<r):((ℕ×ℕ)⊕(ℕ×ℕ))→Modes r m
  | Sum.inl (b,k)=>⟨(b+m+r*k,b),by
      apply Int.modEq_iff_add_fac.mpr
      refine ⟨k,?_⟩
      push_cast;ring⟩
  | Sum.inr (a,k)=>⟨(a,a+(r-m)+r*k),by
      apply Int.modEq_iff_add_fac.mpr
      refine ⟨-(k:ℤ)-1,?_⟩
      push_cast [Nat.cast_sub M.le];ring⟩
theorem mode_left{r m:ℕ}(M:m<r)(b k:ℕ):
    (modeMap M (Sum.inl (b,k))).val=(b+m+r*k,b):=rfl
theorem mode_right{r m:ℕ}(M:m<r)(a k:ℕ):
    (modeMap M (Sum.inr (a,k))).val=(a,a+(r-m)+r*k):=rfl
theorem mode_injective{r m:ℕ}(M:m<r):Function.Injective (modeMap M):=by
  intro x y H
  rcases x with ⟨a,b⟩|⟨a,b⟩ <;>rcases y with ⟨c,d⟩|⟨c,d⟩
  · have E:=congrArg (fun X:Modes r m↦X.val.1) H
    have F:=congrArg (fun X:Modes r m↦X.val.2) H
    rw [mode_left,mode_left] at E F
    dsimp only at E F
    have K:r*b=r*d:=by omega
    have J:b=d:=Nat.eq_of_mul_eq_mul_left (by omega : 0<r) K
    rw [F,J]
  · have E:=congrArg (fun X:Modes r m↦X.val.1) H
    have F:=congrArg (fun X:Modes r m↦X.val.2) H
    rw [mode_left,mode_right] at E F
    dsimp only at E F
    omega
  · have E:=congrArg (fun X:Modes r m↦X.val.1) H
    have F:=congrArg (fun X:Modes r m↦X.val.2) H
    rw [mode_right,mode_left] at E F
    dsimp only at E F
    omega
  · have E:=congrArg (fun X:Modes r m↦X.val.1) H
    have F:=congrArg (fun X:Modes r m↦X.val.2) H
    rw [mode_right,mode_right] at E F
    dsimp only at E F
    have K:r*b=r*d:=by omega
    have J:b=d:=Nat.eq_of_mul_eq_mul_left (by omega : 0<r) K
    rw [E,J]
theorem mode_surjective{r m:ℕ}(M:m<r):Function.Surjective (modeMap M):=by
  intro ab
  obtain ⟨t,T⟩:=Int.modEq_iff_add_fac.mp ab.property
  by_cases H:0≤t
  · refine ⟨Sum.inl (ab.val.2,t.toNat),?_⟩
    apply Subtype.ext
    rw [mode_left]
    apply Prod.ext
    · change ab.val.2+m+r*t.toNat=ab.val.1
      have E:((ab.val.2+m+r*t.toNat:ℕ):ℤ)=(ab.val.1:ℤ):=by
        push_cast [Int.toNat_of_nonneg H]
        linarith only [T]
      exact_mod_cast E
    · rfl
  · let k:=(-t-1).toNat
    have K:(k:ℤ)= -t-1:=Int.toNat_of_nonneg (by omega)
    refine ⟨Sum.inr (ab.val.1,k),?_⟩
    apply Subtype.ext
    rw [mode_right]
    apply Prod.ext
    · rfl
    · change ab.val.1+(r-m)+r*k=ab.val.2
      have E:((ab.val.1+(r-m)+r*k:ℕ):ℤ)=(ab.val.2:ℤ):=by
        push_cast [Nat.cast_sub M.le,K]
        linear_combination T
      exact_mod_cast E
def modeEquiv{r m:ℕ}(M:m<r):((ℕ×ℕ)⊕(ℕ×ℕ))≃Modes r m:=
    Equiv.ofBijective (modeMap M) ⟨mode_injective M,mode_surjective M⟩
theorem actual_mode_equivalence{r m:ℕ}(M:m<r):Function.Bijective (modeMap M):=
    ⟨mode_injective M,mode_surjective M⟩
#print axioms actual_mode_equivalence
end AdS5CFT4.Localization.LensHolonomy
