import AdS5CFT4.SUSY.Lorentz
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Background-field-gauge spin trace for one unit-charged complex W root
pair. The ten-dimensional vector reduced to four dimensions has two
mixing plane polarizations and eight spectator components; the complex
Faddeev–Popov pair removes two spectators. The sixteen squared chiral
fermion components comprise eight two-spin blocks, with relative 1/2 from
squaring the determinant. These Gaussian field/ghost weights are inputs.
We exponentiate the actual spin-one generator 2iF and Pauli generator,
not a presumed fourth-order coefficient. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open AdS5CFT4.SUSY Matrix
open scoped Matrix BigOperators

def vSpin (t : ℝ) : Bispinor := !![0,-(t:ℂ)*Complex.I;(t:ℂ)*Complex.I,0]
def fSpin (t : ℝ) : Bispinor :=
  (-(t:ℂ)*Complex.I) • (pauli ⟨0,1,0,0⟩*pauli ⟨0,0,1,0⟩)
def diagonalSpin (t : ℝ) : Bispinor := diagonal ![(t:ℂ),-(t:ℂ)]
private def U : Bispinor := !![1,1;Complex.I,-Complex.I]
private def V : Bispinor := !![1/2,-Complex.I/2;1/2,Complex.I/2]

private theorem uv : U*V=1 ∧ V*U=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [U,V,mul_apply,Fin.sum_univ_two,one_apply,Complex.I_sq,
      Complex.mul_re,Complex.mul_im] <;> ring_nf <;> norm_num

private def frame : Bispinorˣ := ⟨U,V,uv.1,uv.2⟩

theorem planar_generators (t : ℝ) : vSpin t=↑frame*diagonalSpin t*↑frame⁻¹ ∧
    fSpin t=diagonalSpin t := by
  constructor
  · change vSpin t=U*diagonalSpin t*V
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [vSpin,U,V,diagonalSpin,diagonal_apply,vecMul,dotProduct,Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [fSpin,diagonalSpin,pauli,mul_apply,Fin.sum_univ_two,diagonal_apply,smul_eq_mul] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

theorem actual_bispinor_heat (t : ℝ) :
    (NormedSpace.exp (vSpin t)).trace=((2*Real.cosh t:ℝ):ℂ) ∧
    (NormedSpace.exp (fSpin t)).trace=((2*Real.cosh t:ℝ):ℂ) := by
  obtain ⟨v,f⟩ := planar_generators t
  have d : (NormedSpace.exp (diagonalSpin t)).trace=((2*Real.cosh t:ℝ):ℂ) := by
    rw [diagonalSpin,Matrix.exp_diagonal,Matrix.trace_diagonal,Fin.sum_univ_two]
    simp [Pi.coe_exp,← Complex.exp_eq_exp_ℂ,Real.cosh_eq,Complex.ofReal_exp] <;> ring
  rw [v,f,Matrix.exp_units_conj,trace_units_conj,d]
  trivial

def spinTrace (t : ℝ) : ℝ :=
  ((NormedSpace.exp (vSpin (2*t))).trace + (∑ _i : Fin 8,(1:ℂ)) -
    (∑ _i : Fin 2,(1:ℂ)) - (∑ _i : Fin 8,(NormedSpace.exp (fSpin t)).trace)/2).re

theorem finite_supertrace (t : ℝ) : spinTrace t=4*(Real.cosh t-1)^2 := by
  unfold spinTrace
  rw [(actual_bispinor_heat _).1,(actual_bispinor_heat _).2]
  have eqr : (((2*Real.cosh (2*t):ℝ):ℂ) + (∑ _ : Fin 8,(1:ℂ)) - (∑ _ : Fin 2,(1:ℂ)) -
      (∑ _ : Fin 8,((2*Real.cosh t:ℝ):ℂ))/2) =
      ((2*Real.cosh (2*t)+8-2-8*(2*Real.cosh t)/2 : ℝ):ℂ) := by
    push_cast; simp <;> ring
  rw [eqr,Complex.ofReal_re,Real.cosh_two_mul,Real.sinh_sq]
  ring

#print axioms actual_bispinor_heat
#print axioms finite_supertrace
end AdS5CFT4.Moduli.Schwinger
