import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-! Actual finite-color Cartan path of the thermal Z(N) wall.  The two block
sizes are k,l; N=k+l. All pairs of matrix units are counted before any
planar or large-N approximation. -/
noncomputable section
namespace AdS5CFT4.Gauge.CenterWall

abbrev Color (k l : ℕ) := Fin k ⊕ Fin l

def diag (k l : ℕ) : Color k l → ℝ
  | .inl _ => -(l:ℝ)/(k+l:ℕ)
  | .inr _ => (k:ℝ)/(k+l:ℕ)

def Y (k l : ℕ) : Matrix (Color k l) (Color k l) ℝ := Matrix.diagonal (diag k l)

theorem traceless (k l : ℕ) : Matrix.trace (Y k l) = 0 := by
  simp [Y,Matrix.trace_diagonal,Fintype.sum_sum_type,diag]
  ring

theorem square_trace {k l : ℕ} (h : 0<k+l) :
    Matrix.trace (Y k l * Y k l)=(k:ℝ)*l/(k+l:ℕ) := by
  have hn : ((k+l:ℕ):ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt h)
  rw [Y,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [Fintype.sum_sum_type,diag]
  push_cast at hn ⊢
  field_simp
  ring

def charge {k l : ℕ} (a b : Color k l) : ℝ := diag k l a-diag k l b

def unit {k l : ℕ} (a b : Color k l) : Matrix (Color k l) (Color k l) ℝ :=
  fun i j => if i=a ∧ j=b then 1 else 0

theorem actual_commutator {k l : ℕ} (a b : Color k l) :
    Y k l * unit a b-unit a b *Y k l = charge a b • unit a b := by
  ext i j
  simp only [Y,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  by_cases h : i=a ∧ j=b
  · obtain ⟨rfl,rfl⟩ := h
    simp [unit,charge]
  · simp [unit,charge,h]

theorem charge_left {k l : ℕ} (h : 0<k+l) (a:Fin k) (b:Fin l) :
    charge (Sum.inl a) (Sum.inr b) = -1 := by
  have hn : ((k+l:ℕ):ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt h)
  simp [charge,diag]
  push_cast at hn ⊢
  field_simp
  ring

theorem charge_right {k l : ℕ} (h : 0<k+l) (a:Fin l) (b:Fin k) :
    charge (Sum.inr a) (Sum.inl b) = 1 := by
  have hn : ((k+l:ℕ):ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt h)
  simp [charge,diag]
  push_cast at hn ⊢
  field_simp
  ring

/-- All neutral generators cancel in a relative thermal kernel f(0)=0.
The two charged orientations have the same determinant. -/
theorem actual_charged_sum {k l : ℕ} (h : 0<k+l) (f : ℝ→ℝ) (hf:f 0=0)
    (he : f (-1)=f 1) :
    ∑ a : Color k l, ∑ b : Color k l, f (charge a b) = 2*(k:ℝ)*l*f 1 := by
  simp only [Fintype.sum_sum_type,charge_left h,charge_right h,he]
  simp [charge,diag,hf]
  ring

#print axioms traceless
#print axioms square_trace
#print axioms actual_commutator
#print axioms actual_charged_sum
end AdS5CFT4.Gauge.CenterWall
