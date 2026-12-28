import AdS5CFT4.SUSY.BMNTripleResonanceSum

/-! Ordered matrix elements in the resonant two-step transition. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNTripleResonance
open Real

def reverseMatrix : ℝ := 2*(∑' m:ℤ,reverseMode 1 m)

def forwardMatrix : ℝ := 2*(∑' m:ℤ,forwardMode 1 m)

theorem reverse_summable : Summable (reverseMode 1) := by
  apply (core_summable.mul_left (9/(32*sqrt (1/2)*π^2))).congr
  intro m
  exact (reverse_read m).symm

theorem forward_summable : Summable (forwardMode 1) := by
  apply (core_summable.mul_left (9/(2*sqrt (1/2)*π^2))).congr
  intro m
  exact (forward_read m).symm

theorem reverse_matrix_read :
    reverseMatrix = (9/(16*sqrt (1/2)*π^2))*(∑' m:ℤ,core m) := by
  unfold reverseMatrix
  simp_rw [reverse_read]
  rw [tsum_mul_left]
  ring

theorem forward_matrix_read :
    forwardMatrix = (9/(sqrt (1/2)*π^2))*(∑' m:ℤ,core m) := by
  unfold forwardMatrix
  simp_rw [forward_read]
  rw [tsum_mul_left]
  ring

theorem actual_triple_resonance :
    energy 1 2 = energy (1/2) 1 ∧
    Summable (reverseMode 1) ∧ Summable (forwardMode 1) ∧
    0<reverseMatrix ∧ forwardMatrix=16*reverseMatrix ∧ 0<forwardMatrix := by
  refine ⟨true_resonance.1,reverse_summable,forward_summable,?_,?_,?_⟩
  · rw [reverse_matrix_read]
    exact mul_pos (by positivity) actual_core_positive
  · rw [forward_matrix_read,reverse_matrix_read]
    ring
  · rw [forward_matrix_read]
    exact mul_pos (by positivity) actual_core_positive

 
def alternateReverse : ℝ :=
  2*(-8/π^2)*((1/4)*(1/4)*(1-1/4)^3/sqrt (1-1/4-1/4))*
    2*sin (π*2*(1/4))^2*(2+1/(1-1/4-1/4))*(∑' k:ℕ,tailTerm k)

theorem actual_sum_pair :
    (∑' m:ℤ,core m)=6*(∑' k:ℕ,tailTerm k) := by
  rw [actual_core_sum]
  simp_rw [pair_read]
  rw [tsum_mul_left]

theorem reverse_sign_comparison : alternateReverse = -reverseMatrix := by
  rw [reverse_matrix_read,actual_sum_pair]
  unfold alternateReverse
  rw [show π*(2:ℝ)*(1/4)=π/2 by ring,sin_pi_div_two]
  norm_num
  ring_nf
  simp only [inv_inv]
  <;> ring

theorem alternate_nonzero : alternateReverse < 0 := by
  rw [reverse_sign_comparison]
  linarith [actual_triple_resonance.2.2.2.1]

#print axioms actual_triple_resonance
#print axioms reverse_sign_comparison
end AdS5CFT4.SUSY.BMNTripleResonance
