import AdS5CFT4.Localization.HeavyWilsonCrossNorm
/-! The equal-heavy-state normalized matrix element is the actual
average of the occupied one-body orbitals. Together with the
permutation sign and the unequal one-replacement theorem this
gives all permitted heavy-state values. -/
noncomputable section
open Finset Real
namespace AdS5CFT4.Localization.HeavyWilsonCross
open ChiralArbitrary ChiralSlater ChiralExcitedGram

theorem unit_diagonal{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a)(t:ℝ):
    unitCross a a t=(∑k:Fin N,hermiteGram (a k) (a k) t/((a k).factorial:ℝ))/(N:ℝ):=by
  unfold unitCross
  rw [actual_diagonal a A,←pow_two,sqrt_sq (measured_norm_pos a A).le]
  rw [sum_div,sum_div]
  simp_rw [sum_div]
  apply sum_congr rfl;intro k _
  rw [norm_split a A k]
  have Q:=common_pos a k
  have R:=normProduct_pos N
  have P:0<((a k).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (a k)
  have N0:(N:ℝ)≠0:=by exact_mod_cast (show N≠0 by have:=k.isLt;omega)
  field_simp [Q.ne',R.ne',P.ne',N0]
theorem unit_diag_laguerre{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a)(t:ℝ):
    unitCross a a t=(∑k:Fin N,exp (t^2/2)*assoc (a k) 0 (t^2))/(N:ℝ):=by
  rw [unit_diagonal a A]
  congr 1;apply sum_congr rfl;intro k _
  have T:=exact_gram (a k) 0 t
  simpa [transfer] using T
theorem assoc_pos(n J:ℕ){t:ℝ}(H:0≤t):0<assoc n J t:=by
  unfold assoc
  apply sum_pos' (fun k _↦by positivity)
  refine ⟨0,mem_range.mpr (by omega),?_⟩
  simp only [zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  exact_mod_cast (Nat.choose_pos (by omega : J≤n+J))
theorem unit_symmetric{N:ℕ}(a b:Fin N→ℕ)(t:ℝ):unitCross a b t=unitCross b a t:=by
  unfold unitCross
  rw [symmetric,mul_comm (measuredNorm a) (measuredNorm b)]
theorem unit_diag_positive{N:ℕ}(N0:0<N)(a:Fin N→ℕ)(A:Function.Injective a)(t:ℝ):
    0<unitCross a a t:=by
  rw [unit_diag_laguerre a A]
  apply div_pos _ (by exact_mod_cast N0)
  apply sum_pos' (fun k _↦(mul_pos (exp_pos _) (assoc_pos (a k) 0 (sq_nonneg t))).le)
  exact ⟨⟨0,N0⟩,mem_univ _,mul_pos (exp_pos _) (assoc_pos _ _ (sq_nonneg t))⟩
theorem unit_one_positive{N:ℕ}{a b:Fin N→ℕ}(A:Function.Injective a)(B:Function.Injective b)
    (k:Fin N)(C:∀i,i≠k→a i=b i)(D:a k≠b k){t:ℝ}(T:0<t):0<unitCross a b t:=by
  rcases lt_or_gt_of_ne D with H|H
  · rw [unit_symmetric,unit_laguerre B A k (fun i I↦(C i I).symm) H]
    exact div_pos (mul_pos (mul_pos (mul_pos (exp_pos _) (pow_pos T _)) (assoc_pos _ _ (sq_nonneg t)))
      (sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)))) (by exact_mod_cast (show 0<N by have:=k.isLt;omega))
  · rw [unit_laguerre A B k C H]
    exact div_pos (mul_pos (mul_pos (mul_pos (exp_pos _) (pow_pos T _)) (assoc_pos _ _ (sq_nonneg t)))
      (sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)))) (by exact_mod_cast (show 0<N by have:=k.isLt;omega))
#print axioms unit_one_positive
#print axioms unit_diagonal
#print axioms unit_diag_laguerre
end AdS5CFT4.Localization.HeavyWilsonCross
