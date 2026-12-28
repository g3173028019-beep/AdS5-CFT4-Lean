import AdS5CFT4.SUSY.ScalarRotation
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Common complex kernel of the exterior-square representation in rank four
It is the same algebraic lemma for the SU(4) scalar and SU(2,2) conformal
real forms. It uses only invertibility, not either choice of Hermitian metric. -/
noncomputable section
namespace AdS5CFT4.SUSY.ExteriorKernel
open scoped Matrix
open AdS5CFT4.SUSY.Scalar

def unitSkew (i j : Fin 4) : FourByFour := Matrix.single i j 1 - Matrix.single j i 1

private theorem skew (i j : Fin 4) : (unitSkew i j).transpose = -unitSkew i j := by
  simp [unitSkew,Matrix.transpose_sub,Matrix.transpose_single]

private theorem extra : ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide

private theorem offdiag {A : FourByFour} (hi : IsUnit A.det)
    (h : ∀M : FourByFour, M.transpose= -M → transform A M=M) {k i : Fin 4} (hki : k ≠ i) :
    A k i = 0 := by
  obtain ⟨j,hjk,hji⟩ := extra k i
  have hh := congrArg (fun C : FourByFour ↦ C*A.transpose⁻¹) (h _ (skew i j))
  change (A*unitSkew i j*A.transpose)*A.transpose⁻¹ = unitSkew i j*A.transpose⁻¹ at hh
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (by simpa using hi)] at hh
  simp only [unitSkew,Matrix.mul_sub,Matrix.sub_mul] at hh
  have he := congrFun (congrFun hh k) j
  simpa [hki,hjk.symm,hji] using he

theorem kernel (A : FourByFour) (hi : IsUnit A.det) :
    (∀M : FourByFour, M.transpose= -M → transform A M=M) ↔ A=1 ∨ A= -1 := by
  constructor
  · intro h
    let d (i : Fin 4) := A i i
    have hD : A = Matrix.diagonal d := by
      ext i j; by_cases e:i=j
      · subst j; simp [d]
      · simp [e,offdiag hi h e]
    have pairs (i j : Fin 4) (e : i≠j) : d i*d j=1 := by
      have he:= h _ (skew i j)
      change A*unitSkew i j*A.transpose=unitSkew i j at he
      rw [hD,Matrix.diagonal_transpose] at he
      simpa [Matrix.mul_diagonal,Matrix.diagonal_mul,unitSkew,Matrix.single_apply,e,e.symm]
        using congrFun (congrFun he i) j
    have eq0 (i : Fin 4) : d i=d 0 := by
      obtain ⟨j,hji,hj⟩:=extra i 0
      have q:=pairs 0 j hj.symm
      have hn : d j≠0 := by intro hz; simp [hz] at q
      exact mul_right_cancel₀ hn ((pairs i j hji.symm).trans q.symm)
    have sq : d 0*d 0=1 := by simpa only [eq0 1] using pairs 0 1 (by decide)
    rcases mul_self_eq_one_iff.mp sq with hp|hm
    · left; rw [hD]; ext i j; simp [Matrix.diagonal_apply,Matrix.one_apply,eq0 i,hp]
    · right; rw [hD]; ext i j; by_cases e:i=j
      · subst j; simpa using (eq0 i).trans hm
      · simp [Matrix.diagonal_apply,Matrix.one_apply,e]
  · rintro (rfl|rfl) M _ <;> simp [transform]

#print axioms kernel
end AdS5CFT4.SUSY.ExteriorKernel
