import AdS5CFT4.Protected.SO6SingletMeasuredGram
import AdS5CFT4.Protected.SO6SingletCharacteristic
/-! The full measured four-state Gram, bound to the original
singlet source order. Its exact finite-rank degenerations and
G-selfadjointness of the independently differentiated one-loop
matrix are consequences, not premises of the Gram calculation. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open Matrix Finset MvPolynomial
open AdS5CFT4.Perturbative.QuarticAdjoint
open scoped Classical ComplexConjugate
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

def closedGram(n:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
 let d:=n^2-1
 !![d*(84*d^2-216*d+852)/n^2,d*(24*d^2-336*d+792)/n^2,d*(336*d-48)/n,d*(216*d-168)/n;
    d*(24*d^2-336*d+792)/n^2,d*(144*d^2-96*d+912)/n^2,d*(96*d-288)/n,d*(336*d-48)/n;
    d*(336*d-48)/n,d*(96*d-288)/n,96*d*(3*d+1),48*d*(d+7);
    d*(216*d-168)/n,d*(336*d-48)/n,48*d*(d+7),24*d*(7*d+9)]

theorem actual_closedGram(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N):
 measuredG B=closedGram N:=by
 rw [measured_gram_formula B HB hN]
 ext i j
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
 fin_cases i <;>fin_cases j <;>
   norm_num [closedGram,equalGram,unequalGram,equalA,equalC,equalD,Matrix.smul_apply,
    Matrix.add_apply,nsmul_eq_mul,colDim] <;>
   field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne'] <;>ring

/-- Independently checked source row order, transposed when
viewed as the operator on coefficient columns. -/
def d2Rows(n:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
 !![18*n,-4*n,14,-4;-4*n,8*n,4,-24;24,-24,24*n,0;20,-20,4*n,0]
theorem matches_actual_d2(N:ℕ):
 d2Rows N=(AdS5CFT4.Protected.SixSinglet.rowMatrix N).map Complex.ofReal:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [d2Rows,AdS5CFT4.Protected.SixSinglet.rowMatrix]

theorem gram_d2_identity(n:ℂ)(H:n≠0):
 closedGram n*(d2Rows n).transpose=d2Rows n*closedGram n:=by
 ext i j
 fin_cases i <;>fin_cases j <;>norm_num [closedGram,d2Rows,Matrix.mul_apply,Fin.sum_univ_four] <;>
   field_simp [H] <;>ring

theorem actual_selfadjoint(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N):
 measuredG B*(d2Rows N).transpose=d2Rows N*measuredG B:=by
 -- The real matrix is self-conjugate in this physical rank parameter.
 rw [actual_closedGram B HB hN]
 change closedGram N*(d2Rows N).transpose=d2Rows N*closedGram N
 exact gram_d2_identity _ (by exact_mod_cast hN.ne')

theorem exact_gram_det(n:ℂ)(H:n≠0):
 (closedGram n).det=530841600*n^2*(n^2-9)*(n^2-4)^2*(n^2-1)^4:=by
 unfold closedGram
 rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
 simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ]
 field_simp [H] <;>ring

theorem actual_gram_det(B:TraceBasis N ι)(HB:HermitianColor B)(hN:0<N):
 (measuredG B).det=530841600*(N:ℂ)^2*((N:ℂ)^2-9)*((N:ℂ)^2-4)^2*((N:ℂ)^2-1)^4:=by
 rw [actual_closedGram B HB hN,exact_gram_det _ (by exact_mod_cast hN.ne')]

theorem nondegenerate_rank4(B:TraceBasis N ι)(HB:HermitianColor B)(hN:4≤N):
 (measuredG B).det≠0:=by
 rw [actual_gram_det B HB (by omega)]
 have A:(N:ℂ)^2-9≠0:=by exact_mod_cast
   (show (N:ℝ)^2-9≠0 by nlinarith [show (N:ℝ)≥4 by exact_mod_cast hN])
 have C:(N:ℂ)^2-4≠0:=by exact_mod_cast
   (show (N:ℝ)^2-4≠0 by nlinarith [show (N:ℝ)≥4 by exact_mod_cast hN])
 have D:(N:ℂ)^2-1≠0:=by exact_mod_cast
   (show (N:ℝ)^2-1≠0 by nlinarith [show (N:ℝ)≥4 by exact_mod_cast hN])
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
   (pow_ne_zero _ (by exact_mod_cast (show N≠0 by omega)))) A) (pow_ne_zero _ C)) (pow_ne_zero _ D)

#print axioms actual_closedGram
#print axioms actual_selfadjoint
#print axioms actual_gram_det
#print axioms nondegenerate_rank4
end AdS5CFT4.Protected.RectangularGram
