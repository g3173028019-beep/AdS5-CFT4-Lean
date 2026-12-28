import AdS5CFT4.Perturbative.TransferColorRow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # The measured first jet is the derivative of the actual polynomial transfer matrix

Extracting the linear coefficient of the inhomogeneous tensor product uses the
ordinary Leibniz rule. This identifies the sum of all single marked crossings
with T′(0), rather than defining the Hamiltonian by hand. -/
namespace AdS5CFT4.Perturbative.XXX
open Matrix Polynomial
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

def rowJet (M : Bool→Mat ι K) : Word→Strip ι K
  | []=>0
  | p::w=>marked M p * chain (crossing M) w + crossing M p * rowJet M w

def coefficient {s t : Type*} (A : Matrix s t (Polynomial K)) (d : ℕ) : Matrix s t K :=
  fun i j=>(A i j).coeff d

theorem coeff_first_mul {k l m : Type*} [Fintype l]
    (A : Matrix k l (Polynomial K)) (B : Matrix l m (Polynomial K)) :
    coefficient (A*B) 1=coefficient A 1 * coefficient B 0 + coefficient A 0 * coefficient B 1 := by
  ext i j
  simp [coefficient,Matrix.mul_apply,Polynomial.finsetSum_coeff,Polynomial.mul_coeff_one,
    Finset.sum_add_distrib,Matrix.add_apply,add_comm]

theorem coeff_constant_mul {k l m : Type*} [Fintype l]
    (A : Matrix k l (Polynomial K)) (B : Matrix l m (Polynomial K)) :
    coefficient (A*B) 0=coefficient A 0 * coefficient B 0 := by
  ext i j
  simp [coefficient,Matrix.mul_apply,Polynomial.finsetSum_coeff]

def CL (M : Bool→Mat ι K) (p : Bool) := (M p).map Polynomial.C

theorem normal_jet (M : Bool→Mat ι K) (p : Bool) :
    coefficient (colorV (CL M) Polynomial.X p) 0=crossing M p := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> cases p <;>
    simp [coefficient,colorV_deform,crossing,marked,CL,Matrix.smul_apply,Matrix.add_apply,
      Matrix.kronecker_apply,Matrix.one_apply]

theorem marked_jet (M : Bool→Mat ι K) (p : Bool) :
    coefficient (colorV (CL M) Polynomial.X p) 1=marked M p := by
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> cases p <;>
    simp [coefficient,colorV_deform,crossing,marked,CL,Matrix.smul_apply,Matrix.add_apply,
      Matrix.kronecker_apply,Matrix.one_apply,Polynomial.mul_coeff_one]

theorem chain_jet (M : Bool→Mat ι K) (w : Word) :
    coefficient (chain (colorV (CL M) Polynomial.X) w) 0=chain (crossing M) w ∧
    coefficient (chain (colorV (CL M) Polynomial.X) w) 1=rowJet M w := by
  induction w with
  | nil =>
    constructor <;> ext i j <;> by_cases h : i=j <;> simp [coefficient,chain,rowJet,Matrix.one_apply,h,Polynomial.coeff_one]
  | cons p w ih =>
    simp only [chain,rowJet,coeff_constant_mul,coeff_first_mul,ih.1,ih.2,normal_jet,marked_jet,and_self]

theorem constant_color_word (M : Bool→Mat ι K) (w : Word) :
    chain (CL M) w = (chain M w).map Polynomial.C := by
  induction w with
  | nil=>simp [chain]
  | cons p w ih=>rw [chain,chain,ih,Matrix.map_mul];rfl

/-- Entrywise formal derivative of Tr_aux R_1(u)…R_L(u), evaluated at u=0. -/
def transferDerivative (K : Type*) [CommRing K] (n : ℕ) : Matrix (Row n) (Row n) K :=
  fun x y=>((transfer (Polynomial.X : Polynomial K) n x y).derivative).eval 0

theorem derivative_readout (M : Bool→Mat ι K) (n : ℕ) (x : Row n) :
    (∑ y : Row n, transferDerivative K n x y * (chain M (rowWord n y)).trace)=
    (rowJet M (rowWord n x)).trace := by
  have r:=congrArg (fun p : Polynomial K=>p.coeff 1) (row_observable (CL M) Polynomial.X n x)
  have ht (A : Strip ι (Polynomial K)) : A.trace.coeff 1=(coefficient A 1).trace := by
    simp [Matrix.trace,Matrix.diag_apply,coefficient,Polynomial.finsetSum_coeff]
  rw [ht,(chain_jet M _).2] at r
  simp only [Polynomial.finsetSum_coeff,constant_color_word,←AddMonoidHom.map_trace,Polynomial.coeff_mul_C] at r
  simpa [transferDerivative,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] using r.symm

end
end AdS5CFT4.Perturbative.XXX
#print axioms AdS5CFT4.Perturbative.XXX.derivative_readout
