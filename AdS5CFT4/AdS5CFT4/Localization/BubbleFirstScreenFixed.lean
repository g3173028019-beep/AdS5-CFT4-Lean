import AdS5CFT4.Localization.BubbleFirstScreenStable

/-! Exact compensated torus action on the whole first-screen chain.
One generic positive torus element separates the two rooted regions.
Every stable fixed support must consist of disjoint rooted prefixes
and suffixes; the actual cut count follows without guessing a binomial. -/
open Finset Real
noncomputable section
namespace AdS5CFT4.Localization.BubbleFirstScreen

structure Compensation (m:ℕ)(d:Data)(t c:ℂ)(g:ℕ → ℂ):Prop where
  a:∀j < m,t*g (j+1)*d.a j=g j*d.a j
  b:∀j < m,t*g j*d.b j=g (j+1)*d.b j
  ih:t*g 0*d.ih=c*d.ih
  il:t*c*g m*d.il=d.il
  jh:t*c*d.jh=g 0*d.jh
  jl:t*d.jl=c*g m*d.jl

def fixed(m:ℕ)(d:Data):Prop:=
  ∀t c:ℂ,t ≠ 0 → c ≠ 0 → ∃g:ℕ → ℂ,(∀i ≤ m,g i ≠ 0)∧Compensation m d t c g

def genericColor(m:ℕ):ℂ:=(2:ℂ)^(m+2)

theorem left_value {m:ℕ}{d:Data}{g:ℕ → ℂ}(C:Compensation m d 2 (genericColor m) g):
    ∀i ≤ m,leftReach d i → g i=(2:ℂ)^(m+1-i):=by
  intro i
  induction i with
  | zero=>
    intro I H
    have E:=mul_right_cancel₀ H.1 C.ih
    unfold genericColor at E
    simp only [Nat.sub_zero]
    rw [show m+2=m+1+1 by omega,pow_succ'] at E
    linear_combination E/2
  | succ i IH=>
    intro I H
    have E:=mul_right_cancel₀ (H.2 i (by omega)) (C.a i (by omega))
    have F:=IH (by omega) (left_mono (by omega) H)
    rw [F,show m+1-i=(m+1-(i+1))+1 by omega,pow_succ'] at E
    linear_combination E/2

theorem right_value {m:ℕ}{d:Data}{g:ℕ → ℂ}(C:Compensation m d 2 (genericColor m) g):
    ∀i ≤ m,rightReach m d i → g i=((2:ℂ)^(2*m+3-i))⁻¹:=by
  have D:∀j ≤ m,rightReach m d (m-j) → g (m-j)=((2:ℂ)^(m+3+j))⁻¹:=by
    intro j
    induction j with
    | zero=>
      intro I H
      have E:=mul_right_cancel₀ H.1 (show (2:ℂ)*genericColor m*g m*d.il=1*d.il by simpa using C.il)
      unfold genericColor at E
      rw [show 2*(2:ℂ)^(m+2)=(2:ℂ)^(m+3) by exact (pow_succ' (2:ℂ) (m+2)).symm] at E
      simp only [Nat.sub_zero,Nat.add_zero]
      rw [←one_div]
      exact (eq_div_iff (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))).2 (by simpa only [mul_comm] using E)
    | succ j IH=>
      intro J H
      let i:=m-(j+1)
      have I:i < m:=by dsimp [i];omega
      have E:i+1=m-j:=by dsimp [i];omega
      have F:=mul_right_cancel₀ (H.2 i le_rfl I) (C.b i I)
      rw [E,IH (by omega) (right_mono (by omega) H)] at F
      change g i=_
      rw [show m+3+(j+1)=m+3+j+1 by omega,pow_succ',mul_inv]
      rw [show (2:ℂ)⁻¹*(2^(m+3+j))⁻¹=(2^(m+3+j))⁻¹/2 by ring]
      exact eq_div_iff (by norm_num : (2:ℂ) ≠ 0) |>.2 (by simpa [mul_comm] using F)
  intro i I H
  have E:m-(m-i)=i:=by omega
  have J:=D (m-i) (by omega)
  rw [E] at J
  rw [show m+3+(m-i)=2*m+3-i by omega] at J
  exact J H

theorem left_norm {m:ℕ}{d:Data}{g:ℕ → ℂ}(C:Compensation m d 2 (genericColor m) g)
    {i:ℕ}(I:i ≤ m)(L:leftReach d i):2 ≤ ‖g i‖:=by
  rw [left_value C i I L,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  have E:(2:ℝ)^1 ≤ (2:ℝ)^(m+1-i):=pow_le_pow_right₀ (by norm_num) (by omega)
  simpa only [pow_one] using E

theorem right_norm {m:ℕ}{d:Data}{g:ℕ → ℂ}(C:Compensation m d 2 (genericColor m) g)
    {i:ℕ}(I:i ≤ m)(R:rightReach m d i):‖g i‖ ≤ 1/2:=by
  rw [right_value C i I R,norm_inv,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  rw [one_div]
  have E:(2:ℝ)^1 ≤ (2:ℝ)^(2*m+3-i):=pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_one] at E
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 E

theorem disjoint_roots {m:ℕ}{d:Data}{g:ℕ → ℂ}(C:Compensation m d 2 (genericColor m) g)
    {i:ℕ}(I:i ≤ m)(L:leftReach d i)(R:rightReach m d i):False:=by
  linarith [left_norm C I L,right_norm C I R]

theorem no_reverse {m:ℕ}{d:Data}{g:ℕ → ℂ}(C:Compensation m d 2 (genericColor m) g)
    (G:∀i ≤ m,g i ≠ 0)(j:ℕ)(J:j < m):d.a j=0∨d.b j=0:=by
  by_contra! H
  have A:=mul_right_cancel₀ H.1 (C.a j J)
  have B:=mul_right_cancel₀ H.2 (C.b j J)
  have E:g j=0:=by linear_combination (A+2*B)/3
  exact G j (by omega) E

theorem no_jh {m:ℕ}{d:Data}{g:ℕ → ℂ}(C:Compensation m d 2 (genericColor m) g)
    (S:stable m d):d.jh=0:=by
  by_contra H
  have E:=mul_right_cancel₀ H C.jh
  rcases S 0 (by omega) with L|R
  · rw [left_value C 0 (by omega) L,Nat.sub_zero] at E
    unfold genericColor at E
    rw [show m+2=m+1+1 by omega,pow_succ'] at E
    have F:(2:ℂ)^(m+1)=0:=by linear_combination E/3
    exact (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)) F
  · have F:=right_norm C (show 0 ≤ m by omega) R
    rw [←E,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,genericColor,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at F
    have T:1 ≤ (2:ℝ)^(m+2):=one_le_pow₀ (by norm_num)
    linarith

theorem no_jl {m:ℕ}{d:Data}{g:ℕ → ℂ}(C:Compensation m d 2 (genericColor m) g)
    (S:stable m d):d.jl=0:=by
  by_contra H
  have E:=mul_right_cancel₀ H C.jl
  rcases S m le_rfl with L|R
  · rw [left_value C m le_rfl L,show m+1-m=1 by omega,pow_one] at E
    have F:genericColor m=1:=by linear_combination -E/2
    have J:‖genericColor m‖=1:=by rw [F,norm_one]
    unfold genericColor at J
    rw [norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at J
    have W: (2:ℝ)^1 ≤ (2:ℝ)^(m+2):=pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_one,J] at W
    norm_num at W
  · rw [right_value C m le_rfl R,show 2*m+3-m=m+3 by omega] at E
    unfold genericColor at E
    rw [show m+3=(m+2)+1 by omega,pow_succ' (2:ℂ) (m+2),mul_inv] at E
    have N0:(2:ℂ)^(m+2) ≠ 0:=pow_ne_zero _ (by norm_num)
    field_simp [N0] at E
    norm_num at E

#print axioms left_value
#print axioms right_value
#print axioms disjoint_roots
#print axioms no_reverse
end AdS5CFT4.Localization.BubbleFirstScreen
end
