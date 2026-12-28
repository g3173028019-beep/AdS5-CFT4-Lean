import AdS5CFT4.Perturbative.TwistTwoOPEAllHarmonic
import AdS5CFT4.Perturbative.TwistTwoOPEBlockWeight
/-! Every actual physical charged-2222 leading-twist logarithmic
Taylor coefficient now agrees with the all-even-spin harmonic
spectrum. The source coefficients are the previously measured
box integral, not a sum of putative spectral contributions. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Finset AdS5CFT4.Protected.HighSpin.FiniteOPE

theorem harmonic_real(j:ℕ):harmonic1 j=(_root_.harmonic j:ℝ):=by
  simp [harmonic1,_root_.harmonic,one_div,Rat.cast_sum,Rat.cast_inv,Nat.cast_add]

theorem actual_tree_row (m : ℕ) (h : 0 < m) : treeRow m=1:=by
  unfold treeRow
  calc
    _=∑ r∈range (m+1),if 2 * r ≤ m then 2*legWeight m (2*r) else 0:=by
      apply sum_congr rfl
      intro r _
      by_cases H : 2 * r ≤ m
      · rw [if_pos H,if_pos H]
        have E := actual_tree_weight m (2*r) H
        push_cast at E
        exact E
      · simp [H]
    _=∑ j∈range (m+1),if Even j then 2*legWeight m j else 0:=even_index_sum m (fun j=>2*legWeight m j)
    _=2*(∑ j∈range (m+1),if Even j then legWeight m j else 0):=by
      rw [Finset.mul_sum]
      apply sum_congr rfl;intro j _;split_ifs <;>ring
    _=_:=by rw [actual_even_weights m h];norm_num

theorem actual_log_harmonic (m : ℕ) (h : 0 < m) :
    logRow m=(_root_.harmonic (m-1):ℝ):=by
  unfold logRow
  calc
    _=∑ r∈range (m+1),if 2 * r ≤ m then
      4*(legWeight m (2*r)*(_root_.harmonic (2*r):ℝ)) else 0:=by
      apply sum_congr rfl
      intro r _
      by_cases H : 2 * r ≤ m
      · rw [if_pos H,if_pos H,harmonic_real]
        have E := actual_tree_weight m (2*r) H
        push_cast at E
        linear_combination (2*(_root_.harmonic (2*r):ℝ))*E
      · simp [H]
    _=∑ j∈range (m+1),if Even j then
      4*(legWeight m j*(_root_.harmonic j:ℝ)) else 0:=even_index_sum m (fun j=>4*(legWeight m j*(_root_.harmonic j:ℝ)))
    _=4*(∑ j∈range (m+1),if Even j then
      legWeight m j*(_root_.harmonic j:ℝ) else 0):=by
      rw [Finset.mul_sum]
      apply sum_congr rfl;intro j _;split_ifs <;>ring
    _=_:=all_harmonic m h

theorem measured_source_harmonic (m : ℕ) (h : 2 ≤ m) :
    measuredLog m=(_root_.harmonic (m-1):ℝ):=by
  rw [measuredLog,if_neg (by omega)]
  unfold sourceMoment
  simp only [AdS5CFT4.Protected.HighSpin.FiniteOPE.coeff,Bool.false_eq_true,ite_false]
  rw [←harmonic_real,harmonic1,show m-2+1=m-1 by omega]

theorem actual_source_all_coefficients(m:ℕ):logRow m=measuredLog m:=by
  by_cases H : 2 ≤ m
  · rw [actual_log_harmonic m (by omega),measured_source_harmonic m H]
  · have E : m = 0 ∨ m = 1 := by omega
    rcases E with rfl|rfl
    · simp [logRow,measuredLog,harmonic1]
    · simp [logRow,measuredLog,harmonic1,Finset.sum_range_succ]

end AdS5CFT4.Perturbative.TwistTwoOPE
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.actual_tree_row
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.actual_source_all_coefficients
