import AdS5CFT4.Localization.CurvatureNotebookCauchy
/-! The actual inner-circle/Cauchy projector on every Laurent
monomial. This is used only to evaluate the limiting weak
coefficient, after the genuine all-mode angular expansion. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureContour (z z_ne int_char)
open AdS5CFT4.Localization.CuspLaurent
open AdS5CFT4.Localization.SchurGas (circle)

lemma char_inv_mode(k:ℤ)(t:ℝ):char (-k) t=(char k t)⁻¹:=by
  have H:char k t≠0:=by
    intro E
    have A:=char_norm k t
    rw [E,norm_zero] at A
    norm_num at A
  apply (mul_left_cancel₀ H)
  rw [←char_add,add_neg_cancel,char_zero,mul_inv_cancel₀ H]

lemma inner_zpow(k:ℤ)(t:ℝ):inner t^k=(1/2:ℂ)^k*char k t:=by
  cases k with
  | ofNat n=>
    cases n with
    | zero=>simp [char_zero]
    | succ n=>rw [show (Int.ofNat (n+1))=(n+1:ℕ) by rfl,zpow_natCast,zpow_natCast,inner_pow];push_cast;ring
  | negSucc n=>
    rw [show Int.negSucc n= -((n:ℤ)+1) by omega,zpow_neg,zpow_neg,char_inv_mode,
      show (n:ℤ)+1=((n+1:ℕ):ℤ) by push_cast;ring,zpow_natCast,zpow_natCast,inner_pow]
    field_simp [show (1/2:ℂ)≠0 by norm_num]
    push_cast
    ring

lemma inner_monomial_int(k:ℤ):(∫t,inner t^k ∂circle)=(if k=0 then 1 else 0):=by
  simp_rw [inner_zpow,integral_const_mul,int_char]
  split_ifs with H
  · simp [H]
  · simp

lemma inner_monomial_cont(k:ℤ):Continuous (fun t:ℝ=>inner t^k):=by
  rw [show (fun t:ℝ=>inner t^k)=(fun t:ℝ=>(1/2:ℂ)^k*char k t) by funext t;exact inner_zpow k t]
  exact (char_cont k).const_mul _

lemma proj_monomial_term(k:ℤ)(t:ℝ)(n:ℕ):
    (∫s,inner s^k*(ratioInner t s)^(n+1) ∂circle)=
      if k+(n:ℤ)+1=0 then (z t)⁻¹^(n+1) else 0:=by
  have E(s:ℝ):inner s^k*(ratioInner t s)^(n+1)=
      (z t)⁻¹^(n+1)*(inner s)^(k+(n:ℤ)+1):=by
    unfold ratioInner
    rw [div_pow,div_eq_mul_inv,inv_pow,show k+(n:ℤ)+1=k+((n+1:ℕ):ℤ) by push_cast;ring,
      zpow_add₀ (inner_ne s),zpow_natCast]
    ring
  simp_rw [E]
  rw [integral_const_mul,inner_monomial_int]
  split_ifs <;>simp

theorem actual_monomial_projection(k:ℤ)(t:ℝ):
    projectionOf (fun s=>inner s^k) t=(if k<0 then z t^k else 0):=by
  rw [actual_projection_series _ (inner_monomial_cont k)]
  simp_rw [proj_monomial_term]
  by_cases N:k<0
  · rw [if_pos N]
    let m:=(-k).toNat-1
    have K:(m:ℤ)+1= -k:=by
      unfold m
      have H:((-k).toNat:ℤ)= -k:=Int.toNat_of_nonneg (by omega)
      omega
    rw [tsum_eq_single m]
    · rw [if_pos (by omega: k+(m:ℤ)+1=0)]
      rw [show k= -((m+1:ℕ):ℤ) by push_cast;omega,zpow_neg,zpow_natCast,inv_pow]
    · intro n E
      have H:k+(n:ℤ)+1≠0:=by omega
      simp [H]
  · rw [if_neg N]
    have E(n:ℕ):k+(n:ℤ)+1≠0:=by omega
    simp [E]

#print axioms actual_monomial_projection
end AdS5CFT4.Localization.CurvatureNotebookBessel
