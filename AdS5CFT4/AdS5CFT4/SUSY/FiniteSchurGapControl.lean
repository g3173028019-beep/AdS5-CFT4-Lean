import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
/-! Real secular resolvent of a single state coupled to a finite
Hermitian complementary packet, expressed in an orthonormal
eigenbasis of the complement. The physical packet/eigenbasis
and matrix read are supplied and checked separately. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I]

def window(a g:ℝ):Set ℝ:=Set.Icc (a-g/2) (a+g/2)
def shift(c w:I→ℝ)(x:ℝ):ℝ:=∑i,w i/(x-c i)
def secular(a:ℝ)(c w:I→ℝ)(x:ℝ):ℝ:=a+shift c w x

lemma window_abs{a g x:ℝ}(hx:x∈window a g):|x-a|≤g/2:=by
  obtain ⟨h1,h2⟩:=hx
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem real_gap_denominator(a g x c:ℝ)(hc:g≤|a-c|)(hx:x∈window a g):
    g/2≤|x-c|:=by
  have H:=abs_sub_le a x c
  rw [abs_sub_comm a x] at H
  linarith [window_abs hx]
lemma gap_denominator_ne(a g x c:ℝ)(hg:0<g)(hc:g≤|a-c|)(hx:x∈window a g):
    x-c≠0:=by
  have H:=real_gap_denominator a g x c hc hx
  intro E;rw [E,abs_zero] at H;linarith

theorem actual_shift_bound(a g x:ℝ)(hg:0<g)(c w:I→ℝ)
    (hc:∀i,g≤|a-c i|)(hw:∀i,0≤w i)(hx:x∈window a g):
    |shift c w x|≤(∑i,w i)/(g/2):=by
  unfold shift
  calc
    _≤∑i,|w i/(x-c i)|:=Finset.abs_sum_le_sum_abs _ _
    _=∑i,w i/|x-c i|:=by simp [abs_div,abs_of_nonneg (hw _)]
    _≤∑i,w i/(g/2):=by
      apply Finset.sum_le_sum
      intro i _
      exact div_le_div_of_nonneg_left (hw i) (by linarith) (real_gap_denominator a g x (c i) (hc i) hx)
    _=_:=(Finset.sum_div _ _ _).symm

lemma small_total_shift(g B:ℝ)(hg:0<g)(hB:B≤g^2/16):B/(g/2)≤g/8:=by
  rw [div_le_iff₀ (by positivity :0<g/2)]
  nlinarith

theorem actual_secular_maps_window(a g x:ℝ)(hg:0<g)(c w:I→ℝ)
    (hc:∀i,g≤|a-c i|)(hw:∀i,0≤w i)(hB:∑i,w i≤g^2/16)(hx:x∈window a g):
    secular a c w x∈window a g:=by
  have H:|shift c w x|≤g/8:=(actual_shift_bound a g x hg c w hc hw hx).trans (small_total_shift _ _ hg hB)
  obtain ⟨h1,h2⟩:=abs_le.mp H
  exact ⟨by unfold secular;linarith,by unfold secular;linarith⟩

lemma gap_term_difference(a g x y c w:ℝ)(hg:0<g)(hc:g≤|a-c|)(hw:0≤w)
    (hx:x∈window a g)(hy:y∈window a g):
    |w/(x-c)-w/(y-c)|≤w*|x-y|/(g/2)^2:=by
  have hx0:=gap_denominator_ne a g x c hg hc hx
  have hy0:=gap_denominator_ne a g y c hg hc hy
  have H:w/(x-c)-w/(y-c)=w*(y-x)/((x-c)*(y-c)):=by
    field_simp [hx0,hy0];ring
  rw [H,abs_div,abs_mul w,abs_of_nonneg hw,abs_sub_comm y x,abs_mul]
  apply div_le_div_of_nonneg_left (mul_nonneg hw (abs_nonneg _)) (by positivity)
  rw [pow_two]
  exact mul_le_mul (real_gap_denominator a g x c hc hx) (real_gap_denominator a g y c hc hy)
    (by positivity) (abs_nonneg _)

theorem actual_secular_lipschitz(a g x y:ℝ)(hg:0<g)(c w:I→ℝ)
    (hc:∀i,g≤|a-c i|)(hw:∀i,0≤w i)(hB:∑i,w i≤g^2/16)
    (hx:x∈window a g)(hy:y∈window a g):
    |secular a c w x-secular a c w y|≤|x-y|/4:=by
  have H:((∑i,w i)/(g/2)^2)≤(1/4:ℝ):=by
    rw [div_le_iff₀ (by positivity :0<(g/2)^2)]
    nlinarith
  unfold secular shift
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  calc
    _≤∑i,|w i/(x-c i)-w i/(y-c i)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i,w i*|x-y|/(g/2)^2:=Finset.sum_le_sum fun i _=>gap_term_difference a g x y (c i) (w i) hg (hc i) (hw i) hx hy
    _=(∑i,w i)/(g/2)^2*|x-y|:=by rw [←Finset.sum_div,←Finset.sum_mul];ring
    _≤_:=by
      have E:=mul_le_mul_of_nonneg_right H (abs_nonneg (x-y))
      linarith

#print axioms actual_secular_maps_window
#print axioms actual_secular_lipschitz
end AdS5CFT4.SUSY.FiniteSchur
