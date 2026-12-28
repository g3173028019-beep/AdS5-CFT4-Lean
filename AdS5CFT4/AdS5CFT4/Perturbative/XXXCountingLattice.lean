import AdS5CFT4.Perturbative.XXXCountingPhase
/-! # Exact integer/half-integer Bethe counting lattice.
This is extracted from the actual complex exponential equality; no choice
of principal logarithm is made on the multi-particle product. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.Counting
open Real Complex
theorem phase_lattice {L M:ℕ} (roots:Fin M→ℝ) (i:Fin M):
    rational L M roots i ↔ ∃ n:ℤ,
      2*counting L M roots (roots i)+(L:ℝ)=(M:ℝ)+1+2*(n:ℝ):=by
  rw [phase_quantization]
  let z:=counting L M roots (roots i)
  have E (k:ℕ):(-1:ℂ)^k=Complex.exp ((k:ℂ)*(-((π:ℂ)*Complex.I))):=by
    rw [Complex.exp_natCast_mul,Complex.exp_neg_pi_mul_I]
  rw [E L,E (M+1),←Complex.exp_add,Complex.exp_eq_exp_iff_exists_int]
  change (∃ n:ℤ, -(2*π*z:ℝ)*Complex.I+(L:ℂ)*(-((π:ℂ)*Complex.I))=
      ((M+1:ℕ):ℂ)*(-((π:ℂ)*Complex.I))+(n:ℂ)*(2*π*Complex.I))
    ↔ ∃ n:ℤ,2*z+(L:ℝ)=(M:ℝ)+1+2*(n:ℝ)
  constructor
  · rintro ⟨n,H⟩
    refine ⟨-n,?_⟩
    have Q:=congrArg Complex.im H
    push_cast at Q ⊢
    simp [Complex.add_im,Complex.mul_im,Complex.mul_re] at Q
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  · rintro ⟨n,H⟩
    refine ⟨-n,?_⟩
    apply Complex.ext
    · push_cast
      simp [Complex.add_re,Complex.mul_re,Complex.mul_im]
    · push_cast
      simp [Complex.add_im,Complex.mul_re,Complex.mul_im]
      linear_combination -π*H
end AdS5CFT4.Perturbative.XXX.Counting
#print axioms AdS5CFT4.Perturbative.XXX.Counting.phase_lattice
