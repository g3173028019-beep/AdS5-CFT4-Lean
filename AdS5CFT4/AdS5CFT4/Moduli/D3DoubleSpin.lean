import AdS5CFT4.Moduli.D3SchwingerForm
import AdS5CFT4.Moduli.D3MagneticKernel
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Euclidean constant fields in both orthogonal planes. For a four-spinor
the two magnetic generators are derived from products of explicit
Clifford matrices (constructed from the shared Weyl Pauli representation).
The fourth-order response now tests the second electromagnetic invariant. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Matrix AdS5CFT4.SUSY Real
open scoped Matrix BigOperators Kronecker

def sx := pauli ⟨0,1,0,0⟩
def sy := pauli ⟨0,0,1,0⟩
def sz := pauli ⟨0,0,0,1⟩
abbrev EuSpin := Matrix (Fin 2×Fin 2) (Fin 2×Fin 2) ℂ
def eGamma : Fin 4→EuSpin :=
  ![sx ⊗ₖ (1:Bispinor),sy ⊗ₖ (1:Bispinor),sz ⊗ₖ sx,sz ⊗ₖ sy]
def spinPair (a b:ℝ) : EuSpin :=
  (-(a:ℂ)*Complex.I) • (eGamma 0*eGamma 1)+
  (-(b:ℂ)*Complex.I) • (eGamma 2*eGamma 3)
def sgn (i:Fin 2) : ℝ := ![1,-1] i

theorem gamma_pair_weights (a b:ℝ) : spinPair a b =
    diagonal (fun i:Fin 2×Fin 2 ↦ ((a*sgn i.1+b*sgn i.2:ℝ):ℂ)) := by
  have h : sx*sy=Complex.I • sz ∧ sz*sz=1 := by
    constructor <;> apply Matrix.ext <;> intro i j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
      fin_cases i <;> fin_cases j <;> simp [sx,sy,sz,pauli,smul_eq_mul]
  change (-(a:ℂ)*Complex.I) • ((sx ⊗ₖ (1:Bispinor))*(sy ⊗ₖ (1:Bispinor)))+
    (-(b:ℂ)*Complex.I) • ((sz ⊗ₖ sx)*(sz ⊗ₖ sy)) = _
  rw [←mul_kronecker_mul,←mul_kronecker_mul,h.1,h.2,mul_one]
  apply Matrix.ext; rintro ⟨i,j⟩ ⟨p,q⟩
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [kroneckerMap_apply,sz,pauli,sgn,diagonal_apply,smul_eq_mul,Matrix.one_apply] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem four_spin_heat (a b:ℝ) :
    (NormedSpace.exp (spinPair a b)).trace=((4*cosh a*cosh b:ℝ):ℂ) := by
  rw [gamma_pair_weights,Matrix.exp_diagonal,Matrix.trace_diagonal,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,sgn,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Pi.coe_exp,← Complex.exp_eq_exp_ℂ,← Complex.ofReal_exp]
  norm_cast
  norm_num [Real.exp_add,Real.cosh_eq] <;> ring_nf <;> norm_num <;> ring

def doubleTrace (a b:ℝ) : ℝ :=
  ((NormedSpace.exp (vSpin (2*a))).trace+(NormedSpace.exp (vSpin (2*b))).trace+
    (∑_ : Fin 6,(1:ℂ))-(∑_ : Fin 2,(1:ℂ))-
    (∑_ : Fin 4,(NormedSpace.exp (spinPair a b)).trace)/2).re

theorem true_double_spin (a b:ℝ) : doubleTrace a b=4*(cosh a-cosh b)^2 := by
  rw [doubleTrace,(actual_bispinor_heat _).1,(actual_bispinor_heat _).1,four_spin_heat]
  have e : (((2*cosh (2*a):ℝ):ℂ)+((2*cosh (2*b):ℝ):ℂ)+(∑_ : Fin 6,(1:ℂ))-
    (∑_ : Fin 2,(1:ℂ))-(∑_ : Fin 4,((4*cosh a*cosh b:ℝ):ℂ))/2)=
    ((2*cosh (2*a)+2*cosh (2*b)+6-2-4*(4*cosh a*cosh b)/2:ℝ):ℂ) := by
    push_cast; simp <;> ring
  rw [e,Complex.ofReal_re,cosh_two_mul,cosh_two_mul,sinh_sq,sinh_sq]; ring

def doubleForm (a b t:ℝ) := (shc ((a+b)*t/2))^2*(shc ((a-b)*t/2))^2/
  (shc (a*t)*shc (b*t))

theorem sinh_of_shc (t:ℝ) : sinh t=t*shc t := by
  rcases eq_or_ne t 0 with rfl|h
  · simp
  · rw [shc_value h]; field_simp

theorem true_double_integrand (a b t:ℝ) :
    doubleTrace (a*t) (b*t)/(shc (a*t)*shc (b*t)) =
      (a^2-b^2)^2*t^4*doubleForm a b t := by
  have e : cosh (a*t)-cosh (b*t)=2*sinh ((a+b)*t/2)*sinh ((a-b)*t/2) := by
    have h1:=Real.cosh_add ((a+b)*t/2) ((a-b)*t/2)
    have h2:=Real.cosh_sub ((a+b)*t/2) ((a-b)*t/2)
    rw [show (a+b)*t/2+(a-b)*t/2=a*t by ring] at h1
    rw [show (a+b)*t/2-(a-b)*t/2=b*t by ring] at h2
    rw [h1,h2]; ring
  rw [true_double_spin,e,sinh_of_shc,sinh_of_shc,doubleForm]; ring

#print axioms four_spin_heat
#print axioms true_double_integrand
end AdS5CFT4.Moduli.Schwinger
