import AdS5CFT4.Localization.DefectIndexThetaResidue
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! Actual finite root-of-unity multiplication of the convergent θ₀
q-products, including the zero-mode-removed denominator. -/
namespace AdS5CFT4.Localization.DefectIndexTheta
open Complex Finset Polynomial

theorem one_sub_root_prod {N : ℕ} {w : ℂ} (hN : 0<N)
    (hw : IsPrimitiveRoot w N) (z : ℂ) :
    (∏ j ∈ range N, (1-z*w^j))=1-z^N := by
  by_cases hz : z=0
  · simp [hz,hN.ne']
  have H := congrArg (Polynomial.eval z⁻¹) (X_pow_sub_C_eq_prod hw hN (one_pow N))
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_prod,mul_one] at H
  calc
    _ = ∏ j ∈ range N, (z*(z⁻¹-w^j)) := by
      apply prod_congr rfl
      intro j hj
      field_simp [hz] <;> ring
    _ = z^N * (∏ j ∈ range N, (z⁻¹-w^j)) := by rw [prod_mul_distrib]; simp
    _ = _ := by rw [← H,mul_sub,← mul_pow,mul_inv_cancel₀ hz,one_pow,mul_one]

theorem poch_root_product {q w : ℂ} {N : ℕ} (Q : ‖q‖<1)
    (hN:0<N) (hw:IsPrimitiveRoot w N) (z:ℂ) :
    (∏ j ∈ range N, poch q (z*w^j)) = poch (q^N) (z^N) := by
  unfold poch
  rw [← Multipliable.tprod_finsetProd (fun j hj => multipliable Q (z*w^j))]
  apply tprod_congr
  intro n
  simp_rw [mul_assoc z, mul_comm (w^_) (q^n), ← mul_assoc]
  rw [one_sub_root_prod hN hw, mul_pow, ← pow_mul, Nat.mul_comm n N,pow_mul]

theorem theta_root_product {q w : ℂ} {N : ℕ} (Q : ‖q‖<1)
    (hN:0<N) (hw:IsPrimitiveRoot w N) (z:ℂ) :
    (∏ j ∈ range N, theta q (z*w^j)) = theta (q^N) (z^N) := by
  unfold theta
  rw [prod_mul_distrib,poch_root_product Q hN hw]
  have H : (∏ j ∈ range N, poch q (q/(z*w^j))) =
      ∏ j ∈ range N, poch q ((q/z)*(w⁻¹)^j) := by
    apply prod_congr rfl
    intro j hj
    rw [div_mul_eq_div_mul_one_div, inv_pow, one_div]
  rw [H,poch_root_product Q hN hw.inv,div_pow]

theorem root_poch_removed {q w : ℂ} {n : ℕ} (Q : ‖q‖<1)
    (hw : IsPrimitiveRoot w (n+1)) :
    (∏ j ∈ range n, poch q (q*w^(j+1))) =
      poch (q^(n+1)) (q^(n+1)) / poch q q := by
  have H := poch_root_product Q (by omega : 0<n+1) hw q
  rw [Finset.prod_range_succ'] at H
  simp only [pow_zero,mul_one] at H
  apply (eq_div_iff (poch_q_nonzero Q)).mpr
  simpa only [mul_comm] using H

theorem theta_root_removed {q w : ℂ} {n : ℕ} (Q : ‖q‖<1)
    (hw : IsPrimitiveRoot w (n+1)) :
    (∏ j ∈ range n, theta q (w^(j+1))) =
      (n+1:ℂ)*(poch (q^(n+1)) (q^(n+1))/poch q q)^2 := by
  have H j : theta q (w^(j+1)) =
      (1-w^(j+1))*poch q (q*w^(j+1))*poch q (q*(w⁻¹)^(j+1)) := by
    unfold theta
    rw [split Q (w^(j+1)),mul_comm (w^(j+1)) q,div_eq_mul_inv,inv_pow]
  simp_rw [H]
  rw [prod_mul_distrib,prod_mul_distrib,hw.prod_one_sub_pow_eq_order,
    root_poch_removed Q hw,root_poch_removed Q hw.inv]
  ring

#print axioms theta_root_product
#print axioms theta_root_removed
end AdS5CFT4.Localization.DefectIndexTheta
