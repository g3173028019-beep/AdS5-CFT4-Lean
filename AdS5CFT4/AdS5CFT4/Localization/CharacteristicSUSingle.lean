import AdS5CFT4.Localization.CharacteristicCenterConfluent
import AdS5CFT4.Localization.CharacteristicHeatVariance
/-! Exact single characteristic polynomial under the tracefree
Hermitian Weyl model. The U(N) monic unit-variance Hermite polynomial
is changed to variance 1+1/N by the actual center deconvolution. -/
open Matrix Polynomial Real MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.CharacteristicCenter
open CharacteristicHeat
def effectiveWidth(N:ℕ):ℝ:=sqrt (1+1/(N:ℝ))
lemma width_pos(N:ℕ):0<effectiveWidth N:=by unfold effectiveWidth;positivity
lemma width_sq(N:ℕ):effectiveWidth N^2=1+signedScale N^2:=by
  unfold effectiveWidth signedScale
  rw [sq_sqrt (by positivity),neg_sq,inv_pow,sq_sqrt (Nat.cast_nonneg N),one_div]
lemma oneProbeNumerator(N:ℕ):numerator N (0:cartan 1)=hermiteR N:=by
  unfold numerator
  rw [Matrix.det_fin_one]
  simp
lemma oneProbeDelta:(Matrix.vandermonde (0:cartan 1)).det=1:=by
  rw [Matrix.det_fin_one]
  simp [Matrix.vandermonde]
theorem su_single_polynomial(N:ℕ)(H:0<N):
    actualSU N (0:cartan 1)=scaledHermite (effectiveWidth N) N:=by
  have U:=exact_SU_heat N H (0:cartan 1)
  rw [oneProbeDelta,one_smul,oneProbeNumerator] at U
  apply (heat (signedScale N) (scale_ne_zero H)).injective
  rw [U,heat_variance _ _ _ (width_pos N).ne' (width_sq N)]
/-- Actual finite-rank tracefree eigenvalue integral, with the
nontrivial variance correction even though the original background
real color coordinate variance was one. -/
theorem su_single_actual(N:ℕ)(H:0<N)(h:ℝ):
    fullSU N (0:cartan 1) h=
      (effectiveWidth N)^N*(hermiteR N).eval (h/effectiveWidth N):=by
  rw [←actual_SU_eval,su_single_polynomial N H,scaled_eval]
  congr 1
  rw [div_eq_mul_inv,mul_comm]
theorem original_product(N:ℕ)(h:ℝ):
    fullSU N (0:cartan 1) h=
      (∫x:cartan N,weylWeight x*∏i,(h-traceFree x i) ∂gaussianCartan N)/partition N:=by
  simp [fullSU,rawSU,insert]
#print axioms su_single_actual
end AdS5CFT4.Localization.CharacteristicCenter
