import AdS5CFT4.SUSY.RadialDuhamelSpectralKernel
import AdS5CFT4.SUSY.RadialDuhamelCorrelation
/-! Actual radial response and marginal derivative in the
fixed physical Hermitian spectrum at a selected coupling.
The spectral coordinate transformation is isometric in the
measured Gram and does not require tracking a spectral basis.
All virtual transitions, INCLUDING equal-energy pairs, are
kept by the smooth measured Duhamel kernel. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix FiniteSchur
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

def spectralVector(H:HMat I)(h:H.IsHermitian)(v:Option I→ℂ):Option I→ℂ:=
  star (h.eigenvectorUnitary:HMat I) *ᵥ v

lemma actual_spectral_vector_norm(H:HMat I)(h:H.IsHermitian)(v:Option I→ℂ):
    normVecSq (spectralVector H h v)=normVecSq v:=by
  unfold spectralVector
  apply unitary_normVecSq
  rw [star_star,←Unitary.coe_star,Unitary.coe_mul_star_self]

theorem actual_spectral_mixed_read(H:HMat I)(h:H.IsHermitian)(Q:HMat I)(u v:Option I→ℂ):
    mixedRead u Q v=mixedRead (spectralVector H h u) (spectralRotate H h Q) (spectralVector H h v):=by
  let U:HMat I:=h.eigenvectorUnitary
  have W:U*star U=1:=by dsimp [U];rw [←Unitary.coe_star,Unitary.coe_mul_star_self]
  unfold mixedRead overlap spectralVector spectralRotate
  change star u ⬝ᵥ Q *ᵥ v=star (star U *ᵥ u) ⬝ᵥ (star U*Q*U) *ᵥ (star U *ᵥ v)
  rw [mulVec_mulVec,mul_assoc (star U*Q) U (star U),W,mul_one,←mulVec_mulVec,
    star_mulVec,←Matrix.star_eq_conjTranspose,star_star,←dotProduct_mulVec,
    mulVec_mulVec,W,one_mulVec]

theorem actual_radial_spectral_source(H:HMat I)(h:H.IsHermitian)(τ:ℝ)(u v:Option I→ℂ):
    mixedRead u (exp (-τ • H)) v=
      ∑i,star (spectralVector H h u i)*(Real.exp (-τ*h.eigenvalues i):ℂ)*spectralVector H h v i:=by
  rw [actual_spectral_mixed_read H h,actual_rotate_radial_exp]
  unfold mixedRead overlap dotProduct
  simp only [Pi.star_apply,Matrix.mulVec_diagonal,Pi.mul_apply,mul_assoc]

theorem actual_radial_spectral_insertion(H:HMat I)(h:H.IsHermitian)(C:HMat I)(τ:ℝ)(u v:Option I→ℂ):
    mixedRead u ((2*Real.pi^2*τ:ℝ) • insert (-τ • H) C (-τ • H)) v=
      ∑i,∑j,star (spectralVector H h u i)*((2*Real.pi^2:ℝ)*spectralRotate H h C i j*
        (transitionKernel τ (h.eigenvalues i) (h.eigenvalues j):ℂ))*spectralVector H h v j:=by
  rw [actual_spectral_mixed_read H h]
  unfold mixedRead overlap
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  erw [actual_rotated_physical_derivative H h C τ i j]
  ring

theorem actual_radial_entry_flow(H:ℝ→HMat I)(C:HMat I)(τ t:ℝ)(h:(H t).IsHermitian)
    (dH:∀i j,HasDerivAt (fun u=>H u i j) (marginalMatrix C i j) t)(i j:Option I):
    HasDerivAt (fun u=>spectralRotate (H t) h (physicalRadial H τ u) i j)
      ((2*Real.pi^2:ℝ)*spectralRotate (H t) h C i j*
        (transitionKernel τ (h.eigenvalues i) (h.eigenvalues j):ℂ)) t:=by
  have D:=actual_radial_marginal_derivative H C τ t dH
  have J:HasDerivAt (fun u=>spectralRotate (H t) h (physicalRadial H τ u) i j)
      (spectralRotate (H t) h ((2*Real.pi^2*τ:ℝ) • insert (-τ • H t) C (-τ • H t)) i j) t:=
    (rotatedEntryCLM (H t) h i j).hasFDerivAt.comp_hasDerivAt t D
  rwa [actual_rotated_physical_derivative] at J

#print axioms actual_radial_spectral_insertion
#print axioms actual_radial_entry_flow
end AdS5CFT4.SUSY.RadialDuhamel
