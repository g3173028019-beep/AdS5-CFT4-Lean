import AdS5CFT4.Localization.LargeChargeRadialLimit
import AdS5CFT4.Localization.SphereBridgeWilsonSpectral
/-! True finite-rank SU(2) circular fundamental Wilson insertion in the
actual tracefree Hermitian Gaussian. The two eigenvalues are opposite
and their squares follow from the genuine trace-square norm. Therefore
the ordinary matrix trace exponential, not a chosen test function,
is exactly a radial cosh readout at this rank. -/
noncomputable section
open Matrix Complex Real Finset
open scoped ComplexConjugate Matrix Matrix.Norms.Operator
namespace AdS5CFT4.Localization.LargeChargeRadial
open JanusGaugeFrame SphereBridge
def scaledMatrix(t:ℝ)(u:SU 2):Matrix (Fin 2) (Fin 2) ℂ:=(t:ℂ) • matrix u
lemma scaled_hermitian(t:ℝ)(u:SU 2):(scaledMatrix t u).IsHermitian:=by
  unfold scaledMatrix
  rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,(hermitian u).eq,Complex.star_def,Complex.conj_ofReal]
lemma scaled_trace(t:ℝ)(u:SU 2):(scaledMatrix t u).trace=0:=by
  rw [scaledMatrix,Matrix.trace_smul,traceless,smul_zero]
lemma scaled_square_trace(t:ℝ)(u:SU 2):((scaledMatrix t u)^2).trace=(t^2*‖u‖^2:ℝ):=by
  rw [scaledMatrix,smul_pow,Matrix.trace_smul,pow_two (matrix u),JanusGaugeFrame.trace_square]
  simp [smul_eq_mul]
def actualCircle(t:ℝ)(u:SU 2):ℝ:=(matrixWilson (scaledMatrix t u)).re/2
theorem actual_circle_radial(t:ℝ)(u:SU 2):
    actualCircle t u=Real.cosh (t*‖u‖/Real.sqrt 2):=by
  let M:=scaledMatrix t u
  let H:=scaled_hermitian t u
  let a:ℝ:=H.eigenvalues 0
  let b:ℝ:=H.eigenvalues 1
  have E:=trace_pow_eigensum M H 1
  simp only [pow_one,Fin.sum_univ_two] at E
  have E':(a:ℂ)+(b:ℂ)=0:=E.symm.trans (scaled_trace t u)
  have A:a+b=0:=by exact_mod_cast E'
  have F:=trace_pow_eigensum M H 2
  rw [Fin.sum_univ_two] at F
  have F':((a:ℂ)^2+(b:ℂ)^2)=((t^2*‖u‖^2:ℝ):ℂ):=F.symm.trans (scaled_square_trace t u)
  have B:a^2+b^2=t^2*‖u‖^2:=by exact_mod_cast F'
  have C:b= -a:=by linarith
  have D:(Real.sqrt (2:ℝ))^2=2:=Real.sq_sqrt (by norm_num)
  have S:a^2=(t*‖u‖/Real.sqrt 2)^2:=by
    rw [C,neg_sq] at B
    rw [div_pow,mul_pow,D]
    linarith
  have K:a=t*‖u‖/Real.sqrt 2 ∨ a= -(t*‖u‖/Real.sqrt 2):=sq_eq_sq_iff_eq_or_eq_neg.mp S
  rw [actualCircle,matrix_exp_eigensum _ H,Fin.sum_univ_two,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]
  change (Real.exp a+Real.exp b)/2=_
  rw [C,←Real.cosh_eq]
  rcases K with K|K
  · rw [K]
  · rw [K,Real.cosh_neg]
#print axioms actual_circle_radial
end AdS5CFT4.Localization.LargeChargeRadial
