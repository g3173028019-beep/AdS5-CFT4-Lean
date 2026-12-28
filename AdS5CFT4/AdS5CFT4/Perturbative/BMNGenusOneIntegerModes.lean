import AdS5CFT4.Perturbative.BMNGenusOneModeSum

/-! # Actual summable integer double-trace mode kernel

The continuum Hamiltonian products give m/[(b−m)^3(b+m)]. Each
positive and negative branch is absolutely summable away from
integer b, by a cubic p-series estimate. Pair the two branches
using genuine integer summation rather than a conditional
principal-value sum.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNGenusOne
open Real Set Filter
open scoped Topology

def rationalMode (b : ℝ) (m : ℤ) := (m:ℝ)/((b-m)^3*(b+m))

theorem rational_tail_real {b x : ℝ} (hx : 0<x) (H : 2*|b| ≤x) :
    |x/((b-x)^3*(b+x))| ≤16/x^3 ∧
    |(-x)/((b+x)^3*(b-x))| ≤16/x^3 := by
  have U := abs_sub_abs_le_abs_sub x b
  have V := abs_sub_abs_le_abs_sub x (-b)
  rw [abs_of_pos hx,abs_sub_comm x b] at U
  rw [abs_of_pos hx,abs_neg,sub_neg_eq_add,add_comm x b] at V
  have A : x/2≤|b-x| := by linarith
  have B : x/2≤|b+x| := by linarith
  have D : 0<x/2 := by positivity
  have E := pow_le_pow_left₀ D.le A 3
  have F := pow_le_pow_left₀ D.le B 3
  constructor
  · rw [abs_div,abs_of_pos hx,abs_mul,abs_pow]
    calc
      _ ≤ x/((x/2)^3*(x/2)) := div_le_div_of_nonneg_left hx.le (by positivity)
        (mul_le_mul E B D.le (pow_nonneg (abs_nonneg _) _))
      _ = _ := by field_simp [hx.ne'];ring
  · rw [abs_div,abs_neg,abs_of_pos hx,abs_mul,abs_pow]
    calc
      _ ≤ x/((x/2)^3*(x/2)) := div_le_div_of_nonneg_left hx.le (by positivity)
        (mul_le_mul F A D.le (pow_nonneg (abs_nonneg _) _))
      _ = _ := by field_simp [hx.ne'];ring

theorem rational_positive_summable (b : ℝ) : Summable (fun m:ℕ=>rationalMode b (m:ℤ)) := by
  have S:=(Real.summable_one_div_nat_pow (p:=3)).mpr (by norm_num)
  apply (S.mul_left 16).of_norm_bounded_eventually_nat
  have E : ∀ᶠ m : ℕ in atTop,2*|b| ≤(m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [E,eventually_gt_atTop (0:ℕ)] with m h hm
  simpa [rationalMode,Real.norm_eq_abs,div_eq_mul_inv] using
    (rational_tail_real (by exact_mod_cast hm) h).1

theorem rational_negative_summable (b : ℝ) : Summable (fun m:ℕ=>rationalMode b (-(m:ℤ))) := by
  have S:=(Real.summable_one_div_nat_pow (p:=3)).mpr (by norm_num)
  apply (S.mul_left 16).of_norm_bounded_eventually_nat
  have E : ∀ᶠ m : ℕ in atTop,2*|b| ≤(m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [E,eventually_gt_atTop (0:ℕ)] with m h hm
  simpa [rationalMode,Real.norm_eq_abs,div_eq_mul_inv,sub_neg_eq_add,sub_eq_add_neg] using
    (rational_tail_real (by exact_mod_cast hm) h).2

theorem rational_summable (b : ℝ) : Summable (rationalMode b) :=
  summable_int_iff_summable_nat_and_neg.mpr ⟨rational_positive_summable b,rational_negative_summable b⟩

theorem rational_pair {b : ℝ} (h : Regular b) (m : ℕ) :
    rationalMode b ((m:ℤ)+1)+rationalMode b (-((m:ℤ)+1))=
      -4*b*weightedMode b m := by
  have D:=den_ne h m
  unfold den at D
  have P : b-((m:ℝ)+1)≠0 := by
    apply sub_ne_zero.mpr
    intro H
    exact h.2 ((m:ℤ)+1) (by exact_mod_cast H)
  have Q : b+((m:ℝ)+1)≠0 := by
    have B:=h.1
    positivity
  let k : ℝ := (m:ℝ)+1
  have E1 : (((m:ℤ)+1:ℤ):ℝ)=k := by simp [k]
  have E2 : ((-((m:ℤ)+1):ℤ):ℝ)= -k := by simp [k]
  simp only [rationalMode,E1,E2,sub_neg_eq_add,←sub_eq_add_neg,weightedMode,term,den]
  change k/((b-k)^3*(b+k))+(-k)/((b+k)^3*(b-k))= -4*b*(k^2*((k^2-b^2)⁻¹)^3)
  change k^2-b^2≠0 at D
  change b-k≠0 at P
  change b+k≠0 at Q
  field_simp [D,P,Q] <;>ring

theorem actual_integer_mode_sum {b : ℝ} (h : Regular b) :
    (∑' m:ℤ,rationalMode b m)= -4*b*(∑' m:ℕ,weightedMode b m) := by
  rw [tsum_int_eq_zero_add_tsum_pnat (rational_summable b)]
  have Z : rationalMode b 0=0 := by simp [rationalMode]
  rw [Z,zero_add]
  have E1 : (∑' m:ℕ+,rationalMode b (m:ℤ))=∑' m:ℕ,rationalMode b ((m:ℤ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (tsum_pnat_eq_tsum_succ (f:=fun m:ℕ=>rationalMode b (m:ℤ)))
  have E2 : (∑' m:ℕ+,rationalMode b (-(m:ℤ)))=∑' m:ℕ,rationalMode b (-((m:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (tsum_pnat_eq_tsum_succ (f:=fun m:ℕ=>rationalMode b (-(m:ℤ))))
  rw [E1,E2]
  have A : Summable (fun m : ℕ=>rationalMode b ((m:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (rational_positive_summable b)
  have B : Summable (fun m : ℕ=>rationalMode b (-((m:ℤ)+1))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (rational_negative_summable b)
  rw [←A.tsum_add B]
  simp_rw [rational_pair h]
  rw [tsum_mul_left]

#print axioms rational_summable
#print axioms actual_integer_mode_sum
end AdS5CFT4.Perturbative.BMNGenusOne
