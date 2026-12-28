import AdS5CFT4.SUSY.SharedSupercommutator
import AdS5CFT4.SUSY.Lorentz
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # The real supertwistor matrix algebra su(2,2|4)
The twistor index is two undotted plus two dotted slots; the separate internal
index is four. In a null twistor frame H=[[0,1],[1,0]]. The real odd matrices
are O(B)=[[0,B],[i B†H,0]], with B arbitrary complex 4×4. This choice of
phase makes the real anticommutator an anti-Hermitian even generator.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Super
open scoped Matrix
open SharedGrading

abbrev S2 := Fin 2
abbrev T4 := S2 ⊕ S2
abbrev F4 := Fin 4
abbrev TMat := Matrix T4 T4 ℂ
abbrev FMat := Matrix F4 F4 ℂ
abbrev SpinFlavor := Matrix T4 F4 ℂ
abbrev SMat := Matrix (T4 ⊕ F4) (T4 ⊕ F4) ℂ

def H : TMat := Matrix.fromBlocks 0 (1 : Bispinor) (1 : Bispinor) 0

@[simp] theorem Hstar : Hᴴ = H := by simp [H, Matrix.fromBlocks_conjTranspose]
@[simp] theorem Hsq : H*H = 1 := by simp [H, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

def evenM (A : TMat) (D : FMat) : SMat := Matrix.fromBlocks A 0 0 D
def oddM (B : SpinFlavor) : SMat := Matrix.fromBlocks 0 B (Complex.I • (Bᴴ*H)) 0

def EvenReal (A : TMat) (D : FMat) : Prop :=
  Aᴴ*H + H*A = 0 ∧ Dᴴ+D=0 ∧ A.trace = D.trace

def superTrace (x : SMat) : ℂ := x.toBlocks₁₁.trace - x.toBlocks₂₂.trace

theorem evenTrace (A : TMat) (D : FMat) : superTrace (evenM A D) = A.trace-D.trace := rfl
theorem oddTrace (B : SpinFlavor) : superTrace (oddM B) = 0 := by simp [superTrace,oddM]

def oddTop (B C : SpinFlavor) : TMat := Complex.I • (B*(Cᴴ*H) + C*(Bᴴ*H))
def oddBottom (B C : SpinFlavor) : FMat := Complex.I • ((Bᴴ*H)*C + (Cᴴ*H)*B)

/-- Odd brackets are calculated by multiplication of the actual 8×8 matrices. -/
theorem odd_odd (B C : SpinFlavor) : superBracket true true (oddM B) (oddM C) =
    evenM (oddTop B C) (oddBottom B C) := by
  simp [superBracket, oddM, evenM, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, oddTop,
    oddBottom, mul_smul_comm, smul_mul_assoc, smul_add]

theorem odd_odd_real (B C : SpinFlavor) : EvenReal (oddTop B C) (oddBottom B C) := by
  constructor
  · simp [oddTop, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.conjTranspose_smul,
      Complex.star_def, smul_mul_assoc, mul_smul_comm, smul_add] <;> abel
  constructor
  · simp [oddBottom, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, Matrix.conjTranspose_smul, Complex.star_def, smul_add] <;> abel
  · simp only [oddTop,oddBottom,Matrix.trace_smul,Matrix.trace_add]
    rw [Matrix.trace_mul_comm B (Cᴴ*H), Matrix.trace_mul_comm C (Bᴴ*H), add_comm]

theorem even_even (A L : TMat) (D E : FMat) :
    superBracket false false (evenM A D) (evenM L E) = evenM (A*L-L*A) (D*E-E*D) := by
  simp [superBracket,evenM, Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add]

theorem even_even_real {A L : TMat} {D E : FMat} (h : EvenReal A D) (g : EvenReal L E) :
    EvenReal (A*L-L*A) (D*E-E*D) := by
  have ha := eq_neg_of_add_eq_zero_left h.1
  have hl := eq_neg_of_add_eq_zero_left g.1
  have hd := eq_neg_of_add_eq_zero_left h.2.1
  have he := eq_neg_of_add_eq_zero_left g.2.1
  constructor
  · simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_assoc,ha,hl,Matrix.mul_neg]
    simp only [← Matrix.mul_assoc,ha,hl,Matrix.neg_mul,neg_neg]
    abel
  constructor
  · simp [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hd,he] <;> abel
  · simp only [Matrix.trace_sub, Matrix.trace_mul_comm L A, Matrix.trace_mul_comm E D, sub_self]

theorem even_odd {A : TMat} {D : FMat} (he : EvenReal A D) (B : SpinFlavor) :
    superBracket false true (evenM A D) (oddM B) = oddM (A*B-B*D) := by
  have ha := eq_neg_of_add_eq_zero_left he.1
  have hd := eq_neg_of_add_eq_zero_left he.2.1
  have et : D * (Complex.I • (Bᴴ*H)) - (Complex.I • (Bᴴ*H))*A = Complex.I • ((A*B-B*D)ᴴ*H) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.sub_mul]
    congr 1
    rw [Matrix.mul_assoc Bᴴ Aᴴ H,ha,hd,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,neg_sub_neg]
    simp only [Matrix.mul_assoc]
  simp only [superBracket, Bool.false_and, Bool.false_eq_true, ite_false, evenM, oddM,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,zero_add,add_zero]
  simp only [sub_eq_add_neg,Matrix.fromBlocks_neg,Matrix.fromBlocks_add,neg_zero,add_zero] at et ⊢
  rw [et]

/-- Graded Jacobi for all parity triples in this actual associative matrix carrier.
The imported dimension-free ring result is shared with the archived 4/3 project. -/
theorem matrix_jacobi (p q r : Bool) (x y z : SMat) :
    superBracket p (q.xor r) x (superBracket q r y z) =
      superBracket (p.xor q) r (superBracket p q x y) z +
      (if p && q then -superBracket q (p.xor r) y (superBracket p r x z)
       else superBracket q (p.xor r) y (superBracket p r x z)) :=
  super_Jacobi p q r x y z

#print axioms odd_odd_real
#print axioms even_odd
#print axioms matrix_jacobi
end AdS5CFT4.SUSY.Super
