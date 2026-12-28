import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # BMN genus-one mode sum: the actual paired cotangent series

For the continuum two-distinct-impurity BMN Hamiltonian of
Beisert–Kristjansen–Plefka–Staudacher, hep-th/0212269 eq.(24),
the virtual two-trace spectrum has integer mode m and daughter
length fraction t. The nonresonant variable is b=n t. This module
uses the rigorously proved Mathlib cotangent expansion to evaluate
a genuinely summable real series. Its derivatives will extract
the cubic energy-denominator kernel; no effective energy-shift
formula is assumed.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNGenusOne
open Real Set Filter
open scoped Topology BigOperators

def Regular (b : ℝ) := 0<b ∧ ∀ k : ℤ,b≠(k:ℝ)

def den (b : ℝ) (m : ℕ) := ((m:ℝ)+1)^2-b^2

def term (b : ℝ) (m : ℕ) := (den b m)⁻¹

def closed (b : ℝ) := 1/(2*b^2)-π*cot (π*b)/(2*b)

theorem regular_complex {b : ℝ} (h : Regular b) : (b:ℂ)∈Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨k,E⟩
  apply h.2 k
  exact_mod_cast E.symm

theorem regular_sin_ne {b : ℝ} (h : Regular b) : sin (π*b)≠0 := by
  exact_mod_cast (sin_pi_mul_ne_zero (regular_complex h))

theorem den_ne {b : ℝ} (h : Regular b) (m : ℕ) : den b m≠0 := by
  have E : b≠(m:ℝ)+1 := by
    intro he
    exact h.2 ((m:ℤ)+1) (by exact_mod_cast he)
  have hb:=h.1
  have F : 0<(m:ℝ)+1+b := by positivity
  unfold den
  rw [sq_sub_sq]
  exact mul_ne_zero F.ne' (sub_ne_zero.mpr E.symm)

theorem cot_term_cast {b : ℝ} (h : Regular b) (m : ℕ) :
    cotTerm (b:ℂ) m=((-2*b*term b m:ℝ):ℂ) := by
  rw [cotTerm_identity (regular_complex h)]
  unfold term den
  push_cast
  have E : (((m:ℂ)+1)^2-(b:ℂ)^2)≠0 := by
    have E0:=den_ne h m
    unfold den at E0
    exact_mod_cast E0
  have hb:=h.1
  have F : (b:ℂ)+(m+1:ℕ)≠0 := by
    exact_mod_cast (show (b:ℝ)+((m+1:ℕ):ℝ)≠0 by push_cast; positivity)
  have G : (b:ℂ)-(m+1:ℕ)≠0 := by
    intro H
    have := sub_eq_zero.mp H
    apply h.2 ((m:ℤ)+1)
    exact_mod_cast this
  push_cast at F G
  field_simp [E,F,G] <;>ring

theorem term_summable {b : ℝ} (h : Regular b) : Summable (term b) := by
  have A := summable_cotTerm (regular_complex h)
  simp_rw [cot_term_cast h] at A
  have B := Complex.summable_ofReal.mp A
  apply (B.mul_left ((-2*b)⁻¹)).congr
  intro m
  field_simp [h.1.ne'] <;>ring

theorem actual_cot_sum {b : ℝ} (h : Regular b) :
    (∑' m:ℕ,term b m)=closed b := by
  have E := cot_series_rep' (regular_complex h)
  change (π:ℂ)*Complex.cot ((π:ℂ)*(b:ℂ))-1/(b:ℂ)=∑' m:ℕ,cotTerm (b:ℂ) m at E
  simp_rw [cot_term_cast h] at E
  rw [←Complex.ofReal_tsum] at E
  have H : π*cot (π*b)-1/b=∑' m:ℕ,-2*b*term b m := by
    apply Complex.ofReal_injective
    push_cast
    simp only [Complex.ofReal_tsum] at E
    push_cast at E
    exact E
  rw [tsum_mul_left] at H
  unfold closed
  field_simp [h.1.ne'] at H ⊢
  linarith [H]

theorem abs_term_square_summable {b : ℝ} (h : Regular b) :
    Summable (fun m:ℕ=>|term b m| ^2) := by
  have S := (term_summable h).norm
  apply S.of_norm_bounded_eventually_nat
  have L := S.tendsto_atTop_zero.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  filter_upwards [L] with m hm
  rw [Real.norm_eq_abs] at hm
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg |term b m|),Real.norm_eq_abs]
  nlinarith [abs_nonneg (term b m)]

theorem abs_term_cube_summable {b : ℝ} (h : Regular b) :
    Summable (fun m:ℕ=>|term b m| ^3) := by
  have S := (term_summable h).norm
  apply S.of_norm_bounded_eventually_nat
  have L := S.tendsto_atTop_zero.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  filter_upwards [L] with m hm
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  rw [Real.norm_eq_abs] at hm ⊢
  have Q := abs_nonneg (term b m)
  calc
    _ = |term b m| ^2*|term b m| := by ring
    _ ≤ |term b m| ^2*1 := mul_le_mul_of_nonneg_left hm.le (sq_nonneg _)
    _ ≤ _ := by nlinarith

#print axioms actual_cot_sum
#print axioms abs_term_cube_summable
end AdS5CFT4.Perturbative.BMNGenusOne
