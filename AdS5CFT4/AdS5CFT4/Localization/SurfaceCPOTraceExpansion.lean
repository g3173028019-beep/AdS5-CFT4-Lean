import AdS5CFT4.Localization.SurfaceCPOCycle

/-! The actual noncommuting quartic trace of the diagonal classical
background plus the off-block fluctuation. Cyclicity collects the
six quadratic fluctuation words into four adjacent and two alternating
terms; no commutative binomial approximation to the matrix source. -/
noncomputable section
open Matrix Finset
namespace AdS5CFT4.Localization.SurfaceCPO

variable {I : Type*} [Fintype I] [LinearOrder I]

def trace4 (A B C D : Matrix I I ℂ) : ℂ :=
  Matrix.trace (A*B*C*D)

theorem trace4_literal (A B C D : Matrix I I ℂ) :
    Matrix.trace (A*B*C*D)=trace4 A B C D:=rfl

theorem trace4_cycle (A B C D : Matrix I I ℂ) :
    trace4 A B C D=trace4 B C D A := by
  unfold trace4
  rw [show A*B*C*D=A*(B*C*D) by noncomm_ring,Matrix.trace_mul_comm]

theorem trace4_expand (B X : Matrix I I ℂ) :
    Matrix.trace ((B+X)^4) = trace4 B B B B + 4*trace4 B B B X +
      4*trace4 B B X X + 2*trace4 B X B X + 4*trace4 B X X X + trace4 X X X X := by
  rw [show (B+X)^4=
    B*B*B*B+B*B*B*X+B*B*X*B+B*B*X*X+
    B*X*B*B+B*X*B*X+B*X*X*B+B*X*X*X+
    X*B*B*B+X*B*B*X+X*B*X*B+X*B*X*X+
    X*X*B*B+X*X*B*X+X*X*X*B+X*X*X*X by noncomm_ring]
  simp only [Matrix.trace_add,trace4_literal]
  rw [trace4_cycle B B X B,trace4_cycle B X B B,trace4_cycle X B B B,
      trace4_cycle B X X B,trace4_cycle X X B B,trace4_cycle X B B X,
      trace4_cycle X B X B,trace4_cycle X X X B,trace4_cycle X X B X,
      trace4_cycle X B X X]
  ring

theorem trace4_indices (A B C D : Matrix I I ℂ) :
    trace4 A B C D=∑i,∑j,∑k,∑l,A i j*B j k*C k l*D l i := by
  unfold trace4
  rw [show A*B*C*D=A*(B*(C*D)) by noncomm_ring]
  simp [Matrix.trace,Matrix.mul_apply,mul_sum,mul_assoc]

def classicalMatrix (β : I→ℂ) : Matrix I I ℂ := Matrix.diagonal β

theorem trace4_classical (β : I→ℂ) :
    trace4 (classicalMatrix β) (classicalMatrix β) (classicalMatrix β) (classicalMatrix β)=
      ∑i,(β i)^4 := by
  unfold trace4 classicalMatrix
  simp only [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Pi.mul_apply]
  apply sum_congr rfl;intro i _;ring

theorem trace4_linear (β : I→ℂ) (X : Matrix I I ℂ) (D : ∀i,X i i=0) :
    trace4 (classicalMatrix β) (classicalMatrix β) (classicalMatrix β) X=0 := by
  rw [trace4_indices]
  simp [classicalMatrix,Matrix.diagonal_apply,ite_mul,mul_ite,D,mul_assoc]

theorem trace4_adjacent (β : I→ℂ) (X : Matrix I I ℂ) :
    trace4 (classicalMatrix β) (classicalMatrix β) X X=∑i,∑j,(β i)^2*X i j*X j i := by
  rw [trace4_indices]
  simp [classicalMatrix,Matrix.diagonal_apply,ite_mul,mul_ite,pow_two]

theorem trace4_alternating (β : I→ℂ) (X : Matrix I I ℂ) :
    trace4 (classicalMatrix β) X (classicalMatrix β) X=∑i,∑j,β i*β j*X i j*X j i := by
  unfold trace4 classicalMatrix
  rw [show Matrix.diagonal β*X*Matrix.diagonal β*X=
    (Matrix.diagonal β*X)*(Matrix.diagonal β*X) by noncomm_ring]
  simp [Matrix.trace,Matrix.mul_apply,Matrix.diagonal_apply,ite_mul,mul_assoc]
  apply sum_congr rfl;intro i _
  rw [mul_sum]
  apply sum_congr rfl;intro j _;ring

theorem trace4_cubic (β : I→ℂ) (X : Matrix I I ℂ) :
    trace4 (classicalMatrix β) X X X=∑i,∑j,∑k,β i*X i j*X j k*X k i := by
  rw [trace4_indices]
  simp [classicalMatrix,Matrix.diagonal_apply,ite_mul,mul_ite]

#print axioms trace4_expand
#print axioms trace4_alternating
end AdS5CFT4.Localization.SurfaceCPO
