import AdS5CFT4.Localization.SphereBridgePairLaw
/-! # Area correlation in the original DGRT chain
For two interior cuts 0<s<t<A, the true determinant of the
finite bridge covariance is s(t−s)(A−t)/A. The correlation
squared is s(A−t)/(t(A−s)), or in three face areas
A1 A2/[(A1+A12)(A2+A12)]. This is from actual increments.
-/
noncomputable section
open Real Finset ProbabilityTheory MeasureTheory
namespace AdS5CFT4.Localization.SphereBridge
open DGWGapGaussian
theorem coeff_square{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i:ℕ):
    dot (coeff d i) (coeff d i)=area d i*(totalArea d-area d i)/totalArea d:=by
  unfold dot
  rw [bridge_coeff_dot d D A.ne' i i le_rfl]
  field_simp [A.ne'] <;>ring
theorem coeff_cross{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i k:ℕ)(I:i≤k):
    dot (coeff d i) (coeff d k)=area d i*(totalArea d-area d k)/totalArea d:=by
  unfold dot
  rw [bridge_coeff_dot d D A.ne' i k I]
  field_simp [A.ne'] <;>ring
theorem pair_determinant{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i k:ℕ)(I:i≤k):
    dot (coeff d i) (coeff d i)*dot (coeff d k) (coeff d k)-
      (dot (coeff d i) (coeff d k))^2=
    area d i*(area d k-area d i)*(totalArea d-area d k)/totalArea d:=by
  rw [coeff_square d D A,coeff_square d D A,coeff_cross d D A i k I]
  field_simp [A.ne'] <;>ring
theorem interior_dot_pos{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i:ℕ)
    (L:0<area d i)(R:area d i < totalArea d):0<dot (coeff d i) (coeff d i):=by
  rw [coeff_square d D A]
  exact div_pos (mul_pos L (sub_pos.mpr R)) A
theorem area_corr{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i k:ℕ)(I:i≤k)
    (L:0<area d i)(M:area d i < area d k)(R:area d k < totalArea d):
    corr (coeff d i) (coeff d k)=sqrt (area d i*(totalArea d-area d k)/(area d k*(totalArea d-area d i))):=by
  have T:0<area d k:=L.trans M
  have J:0<totalArea d-area d i:=sub_pos.mpr (M.trans R)
  have K:0<totalArea d-area d k:=sub_pos.mpr R
  have P:0<dot (coeff d i) (coeff d i):=interior_dot_pos d D A i L (M.trans R)
  have Q:0<dot (coeff d k) (coeff d k):=interior_dot_pos d D A k T R
  rw [corr_read]
  apply (sq_eq_sq₀ (by rw [coeff_cross d D A i k I];positivity) (sqrt_nonneg _)).mp
  rw [div_pow,mul_pow,sq_sqrt P.le,sq_sqrt Q.le,sq_sqrt (by positivity),
    coeff_cross d D A i k I,coeff_square d D A,coeff_square d D A]
  field_simp [A.ne',L.ne',T.ne',J.ne',K.ne'] <;>ring
theorem true_pair_area{m:ℕ}(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i k:ℕ)(I:i≤k)
    (L:0<area d i)(M:area d i < area d k)(R:area d k < totalArea d):
    (gaussianCartan m).map (fun z↦(lin (normalize (coeff d i)) z,lin (normalize (coeff d k)) z))=
      (stdGaussian.prod stdGaussian).map
        (fun p:ℝ×ℝ↦(p.1,corr (coeff d i) (coeff d k)*p.1+
          sqrt (1-(corr (coeff d i) (coeff d k))^2)*p.2)):=by
  have P:=interior_dot_pos d D A i L (M.trans R)
  have Q:=interior_dot_pos d D A k (L.trans M) R
  have E:0<dot (coeff d i) (coeff d i)*dot (coeff d k) (coeff d k)-(dot (coeff d i) (coeff d k))^2:=by
    rw [pair_determinant d D A i k I]
    exact div_pos (mul_pos (mul_pos L (sub_pos.mpr M)) (sub_pos.mpr R)) A
  exact actual_ou_pair _ _ P Q (sub_pos.mpr (corr_square_lt _ _ P Q E))
#print axioms pair_determinant
#print axioms area_corr
#print axioms true_pair_area
end AdS5CFT4.Localization.SphereBridge
