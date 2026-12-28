import AdS5CFT4.SUSY.RadialBernsteinSamples
/-! Finite sample perturbation of the actual alternating filter estimates.
The absolute data errors may align with the alternating coefficients, so
this is an explicit exponential amplification bound rather than a claim of
stable analytic continuation. Only the first n+1 measured samples occur. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Filter BigOperators Set Real
open scoped unitInterval Classical

lemma finite_difference_noise(n k:ℕ)(K:k≤n)(f g:ℕ→ℝ)(ε:ℝ)(E:0≤ε)
    (D:∀m≤n,‖f m-g m‖≤ε):
    ‖finiteDifference n k f-finiteDifference n k g‖≤(2:ℝ)^(n-k)*ε:=by
  unfold finiteDifference
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑j∈Finset.range (n-k+1),‖(-1:ℝ)^j*((n-k).choose j:ℝ)*f (k+j)-
      (-1:ℝ)^j*((n-k).choose j:ℝ)*g (k+j)‖:=norm_sum_le _ _
    _≤∑j∈Finset.range (n-k+1),((n-k).choose j:ℝ)*ε:=by
      apply Finset.sum_le_sum
      intro j hj
      have J:k+j≤n:=by have:=Finset.mem_range.mp hj;omega
      rw [←mul_sub,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (D _ J) (Nat.cast_nonneg _)
    _=_:=by
      rw [←Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose (n-k)

lemma full_binomial_noise_weight(n:ℕ):
    (∑k:Fin (n+1),(n.choose k:ℝ)*(2:ℝ)^(n-(k:ℕ)))=3^n:=by
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>(n.choose k:ℝ)*(2:ℝ)^(n-k))]
  have P:=add_pow (1:ℝ) 2 n
  norm_num at P
  rw [P]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem actual_filter_noise(n:ℕ)(c:ℝ)(f g:ℕ→ℝ)(ε:ℝ)(E:0≤ε)
    (D:∀m≤n,‖f m-g m‖≤ε):
    ‖measuredFilter n c f-measuredFilter n c g‖≤(3:ℝ)^n*ε:=by
  unfold measuredFilter
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑k∈highIndices n c,‖(n.choose k:ℝ)*finiteDifference n k f-
        (n.choose k:ℝ)*finiteDifference n k g‖:=norm_sum_le _ _
    _≤∑k∈highIndices n c,(n.choose k:ℝ)*((2:ℝ)^(n-(k:ℕ))*ε):=by
      apply Finset.sum_le_sum
      intro k _
      rw [←mul_sub,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (finite_difference_noise n k k.is_le f g ε E D) (Nat.cast_nonneg _)
    _≤∑k:Fin (n+1),(n.choose k:ℝ)*((2:ℝ)^(n-(k:ℕ))*ε):=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _=>by positivity
    _=_:=by
      simp_rw [←mul_assoc]
      rw [←Finset.sum_mul,full_binomial_noise_weight]

theorem actual_noisy_cutoff_error(f:ℝ→ℝ)(F:Summable f)(P:∀e,0≤f e)(L:∀e<0,f e=0)
    (h:ℝ)(H:0<h)(a b:ℝ)(G:a<b)(Z:∀e,a<e→e<b→f e=0)(n:ℕ)(N:n≠0)
    (data:ℕ→ℝ)(ε:ℝ)(E:0≤ε)(D:∀m≤n,‖data m-samples f h m‖≤ε):
    ‖measuredFilter n (threshold h a b) data-cutoffWeight f a‖≤
      samples f h 0/(4*(n:ℝ)*transferGap h a b^2)+(3:ℝ)^n*ε:=by
  have A:=actual_filter_noise n (threshold h a b) data (samples f h) ε E D
  have B:=actual_finite_cutoff_error f F P L h H a b G Z n N
  calc
    _≤‖measuredFilter n (threshold h a b) data-measuredFilter n (threshold h a b) (samples f h)‖+
        ‖measuredFilter n (threshold h a b) (samples f h)-cutoffWeight f a‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤_:=by linarith

#print axioms finite_difference_noise
#print axioms full_binomial_noise_weight
#print axioms actual_filter_noise
#print axioms actual_noisy_cutoff_error
end AdS5CFT4.SUSY.RadialSpectralInverse
