import AdS5CFT4.SUSY.FiniteSchurFullGap
import AdS5CFT4.SUSY.FiniteSchurHorizontalState
/-! In the actual full unitary physical spectral frame, Parseval
turns the normalized horizontal marginal state speed into
the true inverse-gap weighted transition norm. This yields a
finite, quantitative bound by the actual source action C V.
No sum over omitted CFT states is inferred. -/
noncomputable section
open BigOperators Matrix Filter Real
open scoped Topology
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

lemma actual_spectral_coordinate(H:HMat I)(h:H.IsHermitian)(q:Option I→ℂ)(i:Option I):
    (star (h.eigenvectorUnitary:HMat I) *ᵥ q) i=overlap ⇑(h.eigenvectorBasis i) q:=by
  simp [Matrix.mulVec,dotProduct,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,overlap,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

lemma spectral_coordinates_norm(H:HMat I)(h:H.IsHermitian)(q:Option I→ℂ):
    (∑i,Complex.normSq (overlap ⇑(h.eigenvectorBasis i) q))=normVecSq q:=by
  simp_rw [←actual_spectral_coordinate H h q]
  change normVecSq (star (h.eigenvectorUnitary:HMat I) *ᵥ q)=normVecSq q
  apply unitary_normVecSq
  rw [star_star,←Unitary.coe_star,Unitary.coe_mul_star_self]

theorem actual_horizontal_gap_bound(H C:ℝ→HMat I)(E:ℝ→ℝ)(v:ℝ→Option I→ℂ)
    (t e δ:ℝ)(hδ:0<δ)(hH:(H t).IsHermitian)
    (he:∀ᶠ u in 𝓝 t,H u *ᵥ v u=(E u:ℂ) • v u)
    (dE:HasDerivAt E e t)(dH:∀i j,HasDerivAt (fun u=>H u i j) (marginalMatrix (C t) i j) t)
    (dv:∀i,DifferentiableAt ℝ (fun u=>v u i) t)(N:normVecSq (v t)=1)
    (gap:∀i,hH.eigenvalues i≠E t→δ≤|E t-hH.eigenvalues i|)
    (simple:∀i,hH.eigenvalues i=E t→∃k:ℂ,⇑(hH.eigenvectorBasis i)=k • v t):
    normVecSq (horizontalVec v t)≤4*π^4/δ^2*normVecSq (C t *ᵥ v t):=by
  rw [←spectral_coordinates_norm (H t) hH (horizontalVec v t),
    ←spectral_coordinates_norm (H t) hH (C t *ᵥ v t),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases A:hH.eigenvalues i=E t
  · obtain ⟨k,Q⟩:=simple i A
    rw [Q]
    have F:overlap (k • v t) (horizontalVec v t)=0:=by
      unfold overlap
      have J:star (k • v t)=star k • star (v t):=by
        funext j
        simp [Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul,mul_comm]
      rw [J,smul_dotProduct,smul_eq_mul]
      have R:=actual_horizontal_orthogonal v t N
      unfold overlap at R
      rw [R,mul_zero]
    rw [F,Complex.normSq_zero]
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  · have R:=actual_horizontal_marginal_read H C E v t e (hH.eigenvalues i)
      hH he dE dH dv (⇑(hH.eigenvectorBasis i)) (actual_basis_eigen (H t) hH i) A
    rw [R,Complex.normSq_div,Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_ofReal,
      ←Complex.ofReal_sub,Complex.normSq_ofReal]
    have T:Complex.normSq ((2*π^2:ℝ):ℂ)=4*π^4:=by rw [Complex.normSq_ofReal];ring
    have B:δ^2≤(E t-hH.eigenvalues i)^2:=by
      rw [←sq_abs (E t-hH.eigenvalues i)]
      exact pow_le_pow_left₀ hδ.le (gap i A) _
    have C':0<(E t-hH.eigenvalues i)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm A))
    have NN:0≤Complex.normSq (mixedRead (⇑(hH.eigenvectorBasis i)) (C t) (v t)):=
      Complex.normSq_nonneg _
    rw [←pow_two (2*π^2),←pow_two (E t-hH.eigenvalues i)]
    change (2*π^2)^2*Complex.normSq (mixedRead (⇑(hH.eigenvectorBasis i)) (C t) (v t))/
      (E t-hH.eigenvalues i)^2≤4*π^4/δ^2*Complex.normSq (mixedRead (⇑(hH.eigenvectorBasis i)) (C t) (v t))
    rw [show (2*π^2)^2=4*π^4 by ring,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) B

#print axioms spectral_coordinates_norm
#print axioms actual_horizontal_gap_bound
end AdS5CFT4.SUSY.FiniteSchur
