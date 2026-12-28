import AdS5CFT4.Localization.WallHiggsMoment
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Every non-full-rank square matrix genuinely factors through a smaller
vector space; in particular every nilpotent matrix admits the required
successive rank-dropping quiver factorization. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix LinearMap Module

theorem nilpotent_range_le {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : IsNilpotent M) :
    Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ n := by
  obtain ⟨r,hr⟩ := h
  let f := M.mulVecLin
  have hrank := f.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hrank
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hf := LinearMap.ker_eq_bot.mp hbot
    have hinj (j : ℕ) : Function.Injective ((M^j).mulVecLin) := by
      induction j with
      | zero => simpa [Matrix.mulVecLin_one, LinearMap.id_coe] using (Function.injective_id : Function.Injective (id : (Fin (n+1) → ℂ) → _))
      | succ j ih =>
        rw [pow_succ, Matrix.mulVecLin_mul, LinearMap.coe_comp]
        exact ih.comp hf
    have hz := hinj r
    rw [hr, Matrix.mulVecLin_zero] at hz
    have h01 : (0 : Fin (n+1) → ℂ) = 1 := hz (by simp)
    have H := congrFun h01 (0 : Fin (n+1))
    norm_num at H
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker f) := by
    exact Nat.pos_of_ne_zero (fun h0 => hk (Submodule.finrank_eq_zero.mp h0))
  change Module.finrank ℂ (LinearMap.range f) ≤ n
  omega

theorem rank_factor {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ n) :
    ∃ A : Matrix (Fin (n+1)) (Fin n) ℂ, ∃ B : Matrix (Fin n) (Fin (n+1)) ℂ,
      A*B = M := by
  let f := M.mulVecLin
  let R := LinearMap.range f
  let r := Module.finrank ℂ R
  let E : R ≃ₗ[ℂ] (Fin r → ℂ) := (Module.finBasis ℂ R).equivFun
  let P : (Fin n → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    LinearMap.funLeft ℂ ℂ (Fin.castLE h)
  have hp : Function.Surjective P := LinearMap.funLeft_surjective_of_injective ℂ ℂ
    _ (Fin.castLE_injective h)
  obtain ⟨S,hS⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let a := R.subtype.comp (E.symm.toLinearMap.comp P)
  let b := S.comp (E.toLinearMap.comp f.rangeRestrict)
  refine ⟨a.toMatrix', b.toMatrix', ?_⟩
  rw [← LinearMap.toMatrix'_comp, ← Matrix.toMatrix'_mulVecLin M]
  congr 1
  apply LinearMap.ext
  intro x
  funext i
  change ((E.symm (P (S (E (f.rangeRestrict x))))) : Fin (n+1) → ℂ) i = f x i
  have he := LinearMap.congr_fun hS (E (f.rangeRestrict x))
  change P (S (E (f.rangeRestrict x))) = E (f.rangeRestrict x) at he
  rw [he, E.symm_apply_apply]
  rfl

theorem nilpotent_factor {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : IsNilpotent M) :
    ∃ A : Matrix (Fin (n+1)) (Fin n) ℂ, ∃ B : Matrix (Fin n) (Fin (n+1)) ℂ,
      A*B = M ∧ IsNilpotent (B*A) := by
  obtain ⟨A,B,hAB⟩ := rank_factor M (nilpotent_range_le M h)
  refine ⟨A,B,hAB,?_⟩
  obtain ⟨r,hr⟩ := h
  have H (j : ℕ) : (B*A)^(j+1) = B*(A*B)^j*A := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ _ (j+1), ih, pow_succ (A*B) j]
      simp only [Matrix.mul_assoc]
  exact ⟨r+1,by rw [H,hAB,hr]; simp⟩

#print axioms nilpotent_factor
end AdS5CFT4.Localization.WallHiggs
