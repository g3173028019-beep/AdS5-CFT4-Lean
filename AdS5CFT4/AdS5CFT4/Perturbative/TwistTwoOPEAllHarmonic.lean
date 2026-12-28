import AdS5CFT4.Perturbative.TwistTwoOPELogReadout
/-! Exact all-spin weighted harmonic sum, obtained by evaluating
the two independently derived representations of the same
even-projected Legendre polynomial. No harmonic OPE formula
in the input. This is the central inverse spectral bridge. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Finset Polynomial AdS5CFT4.SUSY.RChannel

theorem read_even(m:ℕ):
    logReadout m (evenExpansion m)=
      -2*(∑ j∈range (m+1),if Even j then legWeight m j*(_root_.harmonic j:ℝ) else 0):=by
  unfold evenExpansion
  rw [map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases h:Even j
  · rw [if_pos h,if_pos h,←smul_eq_C_mul,map_smul,smul_eq_mul,
      legendre_readout m j (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring
  · simp [h]

theorem actual_even_harmonic(m:ℕ)(h:0<m):
    4*(∑ j∈range (m+1),if Even j then legWeight m j*(_root_.harmonic j:ℝ) else 0)=
      (_root_.harmonic m:ℝ)-1/(m:ℝ):=by
  have E:=congrArg (fun f:ℝ[X]=>logReadout m f) (actual_even_expansion m)
  rw [read_even,←smul_eq_C_mul,map_smul,smul_eq_mul,map_add,log_monomial m h,log_reflect] at E
  linear_combination -2*E

theorem harmonic_predecessor(m:ℕ)(h:0<m):
    (_root_.harmonic m:ℝ)-1/(m:ℝ)=(_root_.harmonic (m-1):ℝ):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [harmonic_succ]
  push_cast
  simp [one_div]

theorem all_harmonic(m:ℕ)(h:0<m):
    4*(∑ j∈range (m+1),if Even j then legWeight m j*(_root_.harmonic j:ℝ) else 0)=
      (_root_.harmonic (m-1):ℝ):=by
  rw [actual_even_harmonic m h,harmonic_predecessor m h]

end AdS5CFT4.Perturbative.TwistTwoOPE
#print axioms AdS5CFT4.Perturbative.TwistTwoOPE.all_harmonic
