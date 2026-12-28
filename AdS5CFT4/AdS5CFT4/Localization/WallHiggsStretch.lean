import AdS5CFT4.Localization.WallHiggsGaugeEnergy

/-! Scaling an arbitrary Hermitian projection at a single complex gauge
node gives an exact finite change of the arrow norm. No differentiation
of the interacting quotient is used. -/
namespace AdS5CFT4.Localization.WallHiggs
open Matrix

def stretch {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (a : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  1 + ((a:ℂ)-1) • P

theorem stretch_mul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P*P=P)
    (a b : ℝ) : stretch P a*stretch P b = stretch P (a*b) := by
  unfold stretch
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, hP]
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem stretch_inv {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P*P=P)
    {a : ℝ} (ha:a≠0) : stretch P a*stretch P a⁻¹=1 := by
  rw [stretch_mul P hP,mul_inv_cancel₀ ha]
  simp [stretch]

theorem stretch_adjoint {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : Pᴴ=P)
    (a : ℝ) : (stretch P a)ᴴ=stretch P a := by
  simp [stretch,Matrix.conjTranspose_add, Matrix.conjTranspose_smul,hP]

noncomputable def projectionRead {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.trace (P*M)).re

theorem trace_stretch {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    (Matrix.trace (stretch P s*M)).re =
      (Matrix.trace M).re+(s-1)*projectionRead P M := by
  simp [stretch,projectionRead,Matrix.add_mul, Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,Complex.mul_re]

theorem frob_stretch_left {n : ℕ} {b : Type*} [Fintype b]
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P*P=P) (hs : Pᴴ=P)
    (a : ℝ) (A : Matrix (Fin n) b ℂ) :
    frob (stretch P a*A) = frob A+(a*a-1)*projectionRead P (A*Aᴴ) := by
  unfold frob
  rw [Matrix.conjTranspose_mul,stretch_adjoint P hs]
  have H : Matrix.trace ((stretch P a*A)*(Aᴴ*stretch P a)) =
      Matrix.trace ((stretch P a*stretch P a)*(A*Aᴴ)) := by
    calc
      _ = Matrix.trace (stretch P a*((A*Aᴴ)*stretch P a)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((A*Aᴴ)*stretch P a)*stretch P a) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((A*Aᴴ)*(stretch P a*stretch P a)) := by rw [Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm _ _
  rw [H,stretch_mul P hP,trace_stretch]

theorem frob_stretch_right {n : ℕ} {b : Type*} [Fintype b]
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P*P=P) (hs : Pᴴ=P)
    (a : ℝ) (A : Matrix b (Fin n) ℂ) :
    frob (A*stretch P a) = frob A+(a*a-1)*projectionRead P (Aᴴ*A) := by
  unfold frob
  rw [Matrix.conjTranspose_mul,stretch_adjoint P hs]
  have H : Matrix.trace ((A*stretch P a)*(stretch P a*Aᴴ)) =
      Matrix.trace ((stretch P a*stretch P a)*(Aᴴ*A)) := by
    calc
      _ = Matrix.trace (A*((stretch P a*stretch P a)*Aᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((stretch P a*stretch P a)*Aᴴ)*A) := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc]
  rw [H,stretch_mul P hP,trace_stretch,Matrix.trace_mul_comm Aᴴ A]

#print axioms stretch_inv
#print axioms frob_stretch_left
#print axioms frob_stretch_right
end AdS5CFT4.Localization.WallHiggs
