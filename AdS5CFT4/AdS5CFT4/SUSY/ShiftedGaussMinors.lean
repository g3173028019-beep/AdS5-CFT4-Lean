import AdS5CFT4.SUSY.PositiveGaussKernels

/-! # Ordered minors after the spin shift in the true 4d partial wave
The upper Gauss seed has H=L+k, k=ℓ+1. Shift its coefficient array by
exactly k slots *before* forming the alternant. Its ratio to the lower array
is nondecreasing: the potentially n-dependent comparison reduces to the
positive number k(2L+k−1). This yields a genuinely positive Schur expansion. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveBlock
open Finset

def shifted (h:ℝ) (k a:ℕ) : ℝ := if k≤a then coeff h (a-k) else 0

theorem shifted_add (h:ℝ) (k n:ℕ) : shifted h k (n+k)=coeff h n := by simp [shifted]
theorem shifted_below (h:ℝ) {k n:ℕ} (lt:n<k) : shifted h k n=0 := if_neg (not_le.mpr lt)
theorem shifted_nonneg {h:ℝ} (hh:0<h) (k n:ℕ) : 0≤shifted h k n := by
  unfold shifted;split_ifs;exact (coeff_pos hh _).le;rfl

theorem ratio_step_shift {L:ℝ} (L0:0<L) {k:ℕ} (k1:0<k) (n:ℕ) :
    step L (n+k)≤step (L+k) n := by
  unfold step;push_cast
  have hk:1≤(k:ℝ) := by exact_mod_cast k1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have p:(0:ℝ)≤(L+k+n)^2*(k*(2*L+k-1)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith))
  linear_combination p

theorem shifted_ratio_mono {L:ℝ} (L0:0<L) {k:ℕ} (k1:0<k) :
    Monotone (fun n ↦ shifted (L+k) k n/coeff L n) := by
  apply monotone_nat_of_le_succ;intro n
  by_cases le:k≤n
  · obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le le
    have e':n=j+k := by omega
    rw [e']
    rw [shifted_add,show j+k+1=(j+1)+k by omega,shifted_add]
    rw [div_le_div_iff₀ (coeff_pos L0 _) (coeff_pos L0 _)]
    rw [show j+1+k=(j+k)+1 by omega]; simp only [coeff]
    have m:=mul_le_mul_of_nonneg_right (ratio_step_shift L0 k1 j)
      (mul_nonneg (coeff_pos (show 0<L+k by positivity) j).le (coeff_pos L0 (j+k)).le)
    convert m using 1 <;> ring
  · rw [shifted_below _ (lt_of_not_ge le),zero_div]
    exact div_nonneg (shifted_nonneg (by positivity) ..) (coeff_pos L0 _).le

def schurWeight (L:ℝ) (k a b:ℕ) :=
  shifted (L+k) k a*coeff L b-shifted (L+k) k b*coeff L a

theorem schurWeight_nonneg {L:ℝ} (L0:0<L) {k:ℕ} (k1:0<k) {a b:ℕ} (ba:b≤a) :
    0≤schurWeight L k a b := sub_nonneg.mpr
  ((div_le_div_iff₀ (coeff_pos L0 _) (coeff_pos L0 _)).mp (shifted_ratio_mono L0 k1 ba))

#print axioms schurWeight_nonneg
end AdS5CFT4.SUSY.PositiveBlock
