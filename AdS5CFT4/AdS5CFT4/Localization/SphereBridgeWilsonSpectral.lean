import AdS5CFT4.Localization.SphereBridgeTraceExp
import AdS5CFT4.Localization.SphereBridgeProjectorGeometry
/-! # True spectral representation of the existing Wilson trace
No independent largest-eigenvalue formula is postulated. The
Hermitian spectral theorem is applied to the original convergent
matrix exponential series. Its positive trace is bounded below
by the exponential of any actual diagonal entry.
-/
noncomputable section
open Matrix Finset Complex
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm
theorem trace_pow_eigensum{N:ℕ}(M:MatN N)(H:M.IsHermitian)(p:ℕ):
    Matrix.trace (M^p)=∑i:Fin N,(H.eigenvalues i:ℂ)^p:=by
  have E:M^p=Unitary.conjStarAlgAut ℂ _ H.eigenvectorUnitary
      (diagonal (fun i:Fin N↦(H.eigenvalues i:ℂ))^p):=by
    rw [map_pow]
    exact congrArg (fun A:MatN N↦A^p) H.spectral_theorem
  rw [E,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,diagonal_pow,trace_diagonal]
  simp only [Pi.pow_apply]
theorem matrix_exp_eigensum{N:ℕ}(M:MatN N)(H:M.IsHermitian):
    matrixWilson M=∑i:Fin N,(Real.exp (H.eigenvalues i):ℂ):=by
  have E(p:ℕ):traceTerm p M=∑i:Fin N,(p.factorial:ℂ)⁻¹*(H.eigenvalues i:ℂ)^p:=by
    unfold traceTerm
    rw [trace_pow_eigensum M H,mul_sum]
  have J(i:Fin N):HasSum (fun p:ℕ↦(p.factorial:ℂ)⁻¹*(H.eigenvalues i:ℂ)^p) (Real.exp (H.eigenvalues i):ℂ):=by
    rw [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
    simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (H.eigenvalues i:ℂ)
  have T:=hasSum_sum (s:=univ) (fun i _↦J i)
  exact (trace_term_hasSum M).unique (by simpa only [E] using T)
theorem wilson_re_pos{N:ℕ}[NeZero N](M:MatN N)(H:M.IsHermitian):0<(matrixWilson M).re:=by
  rw [matrix_exp_eigensum M H,Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact sum_pos (fun _ _↦Real.exp_pos _) univ_nonempty
def Uvec{N:ℕ}{M:MatN N}(H:M.IsHermitian):MatN N:=H.eigenvectorUnitary
theorem unitary_row_weight{N:ℕ}{M:MatN N}(H:M.IsHermitian)(i:Fin N):
    ∑j:Fin N,‖Uvec H i j‖^2=1:=by
  have J:Uvec H*(Uvec H)ᴴ=1:=Unitary.coe_mul_star_self _
  have E:=congrFun (congrFun J i) i
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at E
  simp only [conjTranspose_apply,Complex.star_def,Complex.mul_conj] at E
  simp only [Complex.sq_norm]
  exact_mod_cast E
theorem diagonal_weight{N:ℕ}{M:MatN N}(H:M.IsHermitian)(i:Fin N):
    (M i i).re=∑j:Fin N,‖Uvec H i j‖^2*H.eigenvalues j:=by
  have H':M=Uvec H*diagonal (fun j:Fin N↦(H.eigenvalues j:ℂ))*(Uvec H)ᴴ:=H.spectral_theorem
  have E:=congrFun (congrFun H' i) i
  rw [Matrix.mul_apply] at E
  have J(j:Fin N):((Uvec H)*diagonal (fun j:Fin N↦(H.eigenvalues j:ℂ))) i j=((Uvec H) i j)*(H.eigenvalues j:ℂ):=by
    simp [Matrix.mul_diagonal]
  simp_rw [J,conjTranspose_apply,Complex.star_def] at E
  have K(j:Fin N):(Uvec H i j)*(H.eigenvalues j:ℂ)*conj (Uvec H i j)=
      (‖Uvec H i j‖^2*H.eigenvalues j:ℝ):=by
    rw [Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj];ring
  simp_rw [K] at E
  rw [E,Complex.re_sum]
  simp only [Complex.ofReal_re]
theorem diagonal_below_trace_exp{N:ℕ}[NeZero N]{M:MatN N}(H:M.IsHermitian)(i:Fin N):
    Real.exp ((M i i).re)≤(matrixWilson M).re:=by
  obtain ⟨j,_,J⟩:=exists_max_image (s:=univ) H.eigenvalues univ_nonempty
  have E:(M i i).re≤H.eigenvalues j:=by
    rw [diagonal_weight H]
    calc _≤∑k:Fin N,‖Uvec H i k‖^2*H.eigenvalues j:=
        sum_le_sum (fun k K↦mul_le_mul_of_nonneg_left (J k K) (sq_nonneg _))
      _=_:=by rw [←sum_mul,unitary_row_weight H,one_mul]
  rw [matrix_exp_eigensum M H,Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact (Real.exp_le_exp.mpr E).trans (single_le_sum (fun _ _↦Real.exp_nonneg _) (mem_univ j))
theorem eigenprojector_value{N:ℕ}(M:MatN N)(H:M.IsHermitian)(i:Fin N):
    H.eigenvalues i=(Matrix.trace (M*projector (H.eigenvectorBasis i))).re:=by
  rw [H.eigenvalues_eq]
  unfold projector
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  rfl
#print axioms matrix_exp_eigensum
#print axioms diagonal_below_trace_exp
#print axioms eigenprojector_value
end AdS5CFT4.Localization.SphereBridge
