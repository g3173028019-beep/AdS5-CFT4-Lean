import AdS5CFT4.SUSY.ModularDegeneratePath

/-! At a genuine degenerate Hermitian packet, the
first-order secular slope is real as measured in the
actual positive Gram. No assumption of a simple root
or a globally chosen real analytic eigenbranch. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Complex Matrix Finset MarginalSpectral
open scoped ComplexConjugate

variable {I:Type*}[Fintype I][DecidableEq I]

def sourceQuadratic(M:I→I→ℂ)(v:I→ℂ):ℂ:=∑i,∑j,conj (v i)*M i j*v j

lemma hermitian_quadratic_real(M:I→I→ℂ)(H:∀i j,M i j=star (M j i))(v:I→ℂ):
    star (sourceQuadratic M v)=sourceQuadratic M v:=by
  unfold sourceQuadratic
  simp only [Complex.star_def,map_sum,map_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change star (star (v j))*star (M j i)*star (v i)=star (v i)*M i j*v j
  rw [star_star,←H i j]
  ring

lemma quadratic_eigen_read(M:I→I→ℂ)(v:I→ℂ)(e:ℂ)
    (E:∀i,∑j,M i j*v j=e*v i):
    sourceQuadratic M v=e*((∑i,Complex.normSq (v i):ℝ):ℂ):=by
  unfold sourceQuadratic
  have J(i:I):(∑j,conj (v i)*M i j*v j)=conj (v i)*(∑j,M i j*v j):=by
    simp only [mul_assoc,mul_sum]
  simp_rw [J,E]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←Complex.mul_conj]
  ring

theorem actual_degenerate_slope_real(P:SpectralPath I)(E:ℂ)
    (H:∀i j,P.H 0 i j=if i=j then E else 0)(F:P.e 0=E)(N:P.v 0≠0):
    (P.e1 0).im=0:=by
  have A:=hermitian_quadratic_real (P.H1 0) (actual_H1_hermitian P) (P.v 0)
  rw [quadratic_eigen_read _ _ _ (actual_degenerate_first P E H F)] at A
  have L:∃i,P.v 0 i≠0:=by
    by_contra h
    push_neg at h
    apply N
    funext i
    exact h i
  obtain ⟨i,hi⟩:=L
  have B:0<∑j,Complex.normSq (P.v 0 j):=
    lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
      (single_le_sum (fun j _=>Complex.normSq_nonneg _) (mem_univ i))
  have K:=congrArg Complex.im A
  simp only [Complex.star_def,Complex.conj_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add] at K
  have M:(P.e1 0).im*(∑j,Complex.normSq (P.v 0 j))=0:=by linarith
  exact (mul_eq_zero.mp M).resolve_right (ne_of_gt B)

#print axioms hermitian_quadratic_real
#print axioms actual_degenerate_slope_real
end AdS5CFT4.SUSY.ModularSpectrum
