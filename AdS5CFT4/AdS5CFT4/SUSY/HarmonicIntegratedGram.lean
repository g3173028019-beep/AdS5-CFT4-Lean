import AdS5CFT4.SUSY.HarmonicAngularGram
/-! True integrated two-singleton angular H is a self-adjoint
nonnegative algebraic operator in the measured positive Gram.
The proof integrates actual scalar Gram tests after physical
endpoint regularization, with no infinite-dimensional integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MeasureTheory
open scoped Classical Interval ComplexConjugate

lemma measureW_star (θ:ℝ):star (measureW θ)=measureW θ:=by
  simp only [measureW,Complex.star_def,Complex.conj_ofReal]

theorem integrated_Adj:Adj integratedH integratedH := by
  intro u v
  have I:=actual_integrated_test (gramRight u) v
  have J:=actual_integrated_test (gramRight v) u
  change (∫θ in (0:ℝ)..Real.pi/2,gram u (measureW θ • angular θ v))=gram u (integratedH v) at I
  change (∫θ in (0:ℝ)..Real.pi/2,gram v (measureW θ • angular θ u))=gram v (integratedH u) at J
  rw [←gram_hermitian v (integratedH u),←J,←I]
  change conj (∫θ in (0:ℝ)..Real.pi/2,gram v (measureW θ • angular θ u))=_
  rw [←intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [gram_smul_right,←Complex.star_def,map_mul,measureW_star,gram_hermitian]
  rw [angular_Adj θ u v]

lemma measureW_nonneg {θ:ℝ}(H:θ∈Set.Icc 0 (Real.pi/2)):0≤(measureW θ).re := by
  have C:0≤Real.cos θ:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,H.1],H.2⟩
  have S:0≤Real.sin θ:=Real.sin_nonneg_of_mem_Icc ⟨H.1,by linarith [Real.pi_pos,H.2]⟩
  change (0:ℝ)≤2*(Real.cos θ/Real.sin θ)
  exact mul_nonneg (by norm_num) (div_nonneg C S)

theorem integrated_nonneg (v:PairFock):0≤(gram v (integratedH v)).re := by
  have I:=actual_integrated_test (gramRight v) v
  change (∫θ in (0:ℝ)..Real.pi/2,gram v (measureW θ • angular θ v))=gram v (integratedH v) at I
  have H:IntervalIntegrable (fun θ=>gram v (measureW θ • angular θ v)) volume 0 (Real.pi/2):=
    (weighted_test_continuous (gramRight v) v).intervalIntegrable _ _
  have R:=intervalIntegral.intervalIntegral_re H
  change (∫θ in (0:ℝ)..Real.pi/2,(gram v (measureW θ • angular θ v)).re)=
    (∫θ in (0:ℝ)..Real.pi/2,gram v (measureW θ • angular θ v)).re at R
  rw [←I,←R]
  apply intervalIntegral.integral_nonneg (by positivity)
  intro θ hθ
  rw [gram_smul_right,Complex.mul_re]
  have E:(measureW θ).im=0:=Complex.ofReal_im _
  rw [E,zero_mul,sub_zero]
  exact mul_nonneg (measureW_nonneg hθ) (angular_nonneg θ v)

#print axioms integrated_Adj
#print axioms integrated_nonneg
end AdS5CFT4.SUSY.HarmonicPair
