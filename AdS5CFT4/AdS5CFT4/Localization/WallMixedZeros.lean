import AdS5CFT4.Localization.WallMixedActual
/-! Exact physical finite-rank two-source partition zeros, surviving
the true confluent determinant evaluation. -/
noncomputable section
open Real Complex Finset
namespace AdS5CFT4.Localization.WallMixed
open WallHyper WallQuiver WallEnvelope WallRootLimit WallAllSource

theorem cross_zero_root{n:ℕ}(m:E n){t:ℝ}(T:0<t)(i j:Fin n)(L:i<j)(k:ℤ)(K:k≠0)
    (H:t*(m j-m i)=k):
    Z n m (centeredLine n t)=0:=by
  have S:π*t*(m j-m i)=π*k:=by rw [mul_assoc,H]
  have X:π*t*(m j-m i)≠0:=by rw [S];exact mul_ne_zero pi_ne_zero (by exact_mod_cast K)
  have R:sinc (π*t*(m j-m i))=0:=by
    rw [sinc_of_ne_zero X,S,mul_comm π,Real.sin_int_mul_pi,zero_div]
  have P:sincProd m t=0:=by
    unfold sincProd rootProd
    apply prod_eq_zero (mem_univ i)
    apply prod_eq_zero (mem_filter.mpr ⟨mem_univ _,L⟩)
    change |sinc (π*t*(m j-m i))|=0
    rw [R,abs_zero]
  have E:=cross_centered m T
  rw [P,crossNorm,div_eq_zero_iff] at E
  have D:(zeroValue m*zeroValue (centeredLine n t))≠0:=mul_ne_zero (zero_pos _).ne' (zero_pos _).ne'
  rcases E with E|E
  · apply norm_eq_zero.mp
    exact (mul_eq_zero.mp E).resolve_right (WallMassHessian.value_pos n).ne'
  · exact (D E).elim

theorem cross_nonzero_if{n:ℕ}(m:E n){t:ℝ}(T:0<t)
    (H:∀i j:Fin n,i<j→|t*(m j-m i)|<1):
    Z n m (centeredLine n t)≠0:=by
  have P:0<sincProd m t:=by
    unfold sincProd rootProd
    apply prod_pos;intro i _
    apply prod_pos;intro j J
    apply abs_pos.mpr
    apply (sinc_pos _).ne'
    rw [mul_assoc,abs_mul,abs_of_pos pi_pos]
    exact (mul_lt_iff_lt_one_right pi_pos).mpr (H i j (mem_filter.mp J).2)
  intro E
  have C:=cross_centered m T
  rw [crossNorm,E,norm_zero,zero_mul,zero_div] at C
  exact P.ne' C.symm
#print axioms cross_zero_root
#print axioms cross_nonzero_if
end AdS5CFT4.Localization.WallMixed
