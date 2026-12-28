import AdS5CFT4.Localization.MacdonaldElectricCircle
import AdS5CFT4.Localization.MacdonaldNahmPhysical
/-! # Exact tail cancellation of the physical compact root weight
For any real q∈(0,1), t=q^(m+1), the genuine infinite Pochhammer
ratio on the unit circle is exactly this finite Laurent product,
including the vanishing collision point. There is no asymptotic
replacement of the physical weight. -/
open Complex Finset LaurentPolynomial
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
open DefectIndexTheta

theorem poch_cut{q:ℂ}(hq:‖q‖<1)(z:ℂ)(m:ℕ):
    poch q z=(∏j∈range m,(1-z*q^j))*poch q (z*q^m):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [ih,prod_range_succ,split hq (z*q^m)]
    rw [pow_succ,mul_assoc z]
    ring
theorem compact_poch{q:ℝ}(hq:0<q)(hq1:q<1)(x:ℝ)(m:ℕ):
    poch (q:ℂ) (phase x)/poch (q:ℂ) (phase x*(q:ℂ)^(m+1))=
      evalCircle x (posProd q (m+1) 0):=by
  have Q:‖(q:ℂ)‖<1:=by simpa [abs_of_pos hq] using hq1
  have Z:‖phase x*(q:ℂ)^(m+1)‖<1:=by
    rw [norm_mul,phase_norm,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) Q (by omega)
  have H:=small_argument_nonzero Q Z
  rw [poch_cut Q (phase x) (m+1),mul_div_cancel_right₀ _ H]
  unfold posProd
  rw [map_prod]
  apply prod_congr rfl;intro j _
  rw [Nat.add_zero,eval_plus]
  push_cast;ring
theorem compact_poch_inverse{q:ℝ}(hq:0<q)(hq1:q<1)(x:ℝ)(m:ℕ):
    poch (q:ℂ) (phase x)⁻¹/poch (q:ℂ) ((phase x)⁻¹*(q:ℂ)^(m+1))=
      evalCircle x (negProd q (m+1) 0):=by
  have Q:‖(q:ℂ)‖<1:=by simpa [abs_of_pos hq] using hq1
  have Z:‖(phase x)⁻¹*(q:ℂ)^(m+1)‖<1:=by
    rw [norm_mul,norm_inv,phase_norm,inv_one,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) Q (by omega)
  have H:=small_argument_nonzero Q Z
  rw [poch_cut Q (phase x)⁻¹ (m+1),mul_div_cancel_right₀ _ H]
  unfold negProd
  rw [map_prod]
  apply prod_congr rfl;intro j _
  rw [Nat.add_zero,eval_negative]
  simp only [map_sub,map_mul,map_one,Complex.conj_ofReal,phase_conj]
  push_cast;ring
theorem measured_weight_poch{q:ℝ}(hq:0<q)(hq1:q<1)(x:ℝ)(m:ℕ):
    evalCircle x (compactWeight q (m+1))=
      poch (q:ℂ) (phase x)/poch (q:ℂ) (phase x*(q:ℂ)^(m+1))*
      (poch (q:ℂ) (phase x)⁻¹/poch (q:ℂ) ((phase x)⁻¹*(q:ℂ)^(m+1))):=by
  rw [compactWeight,map_mul,compact_poch hq hq1,compact_poch_inverse hq hq1]
#print axioms measured_weight_poch
end AdS5CFT4.Localization.MacdonaldLine
