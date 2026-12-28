import Mathlib
/-! Finite positive-metric uniqueness mechanism for matrix moment maps.
The two moment maps before and after a complex diagonal gauge change
are balanced directed nonnegative squared-entry fluxes. Their
difference is a positive sum of (g_i-g_j)^2/g_j times that flux.
This is the actual finite argument later used for D-flat
complex gauge orbit uniqueness, not assumed Kempf--Ness. -/
open Finset
noncomputable section
namespace AdS5CFT4.Localization.BetaMomentBalance
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def balance (w:ι→ι→ℝ)(i:ι):ℝ:=∑j,(w i j-w j i)
def weighted (g:ι→ℝ)(w:ι→ι→ℝ)(i j:ι):ℝ:=g i/g j*w i j
def score (g:ι→ℝ)(w:ι→ι→ℝ):ℝ:=∑i,∑j,(g i-g j)*w i j
lemma score_balance(g:ι→ℝ)(w:ι→ι→ℝ):score g w=∑i,g i*balance w i:=by
  unfold score balance
  simp_rw [sub_mul,mul_sum,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_comm
lemma score_zero(g:ι→ℝ)(w:ι→ι→ℝ)(W:∀i,balance w i=0):score g w=0:=by
  rw [score_balance]
  simp [W]
lemma positive_score(g:ι→ℝ)(w:ι→ι→ℝ)(G:∀i,0<g i):
    score g (weighted g w)-score g w=
      ∑i,∑j,(g i-g j)^2/(g j)*w i j:=by
  unfold score weighted
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  field_simp [(G j).ne']
theorem balanced_metric_commutes(g:ι→ℝ)(w:ι→ι→ℝ)
    (G:∀i,0<g i)(W:∀i j,0≤w i j)
    (D0:∀i,balance w i=0)(D1:∀i,balance (weighted g w) i=0)
    (i j:ι)(P:0<w i j):g i=g j:=by
  have E:=positive_score g w G
  rw [score_zero g _ D1,score_zero g _ D0,sub_zero] at E
  have N(a b:ι):0≤(g a-g b)^2/g b*w a b:=by positivity [G b,W a b]
  have A:∀a:ι,(∑b,(g a-g b)^2/g b*w a b)=0:=by
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _↦sum_nonneg (fun b _↦N a b))).1 E.symm
      |> fun H a↦H a (mem_univ _)
  have B: (g i-g j)^2/g j*w i j=0:=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _↦N i b)).1 (A i) j (mem_univ _)
  by_contra F
  exact (mul_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr F)) (G j)) P).ne' B
#print axioms balanced_metric_commutes
end AdS5CFT4.Localization.BetaMomentBalance
