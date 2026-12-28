import AdS5CFT4.SUSY.StableColorCentralizer
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
/-! Stable-range actual GL(N) centralizer, rather than assuming
commutation even with singular matrices. The tensor-power
commutator along A+zI is a finite polynomial; the characteristic
polynomial shows all but finitely many shifts are invertible.
The resulting span is exactly the independent site permutations. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset Polynomial
open scoped Classical BigOperators Polynomial

def shift {N:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (z:ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  A+Matrix.scalar _ z

def pencil {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (x y:ColorWord N m) : ℂ[X] :=
  ∏i:Fin m,(Polynomial.C (A (x i) (y i))+
    if x i=y i then Polynomial.X else 0)

lemma eval_pencil {N m:ℕ} (A:Matrix (Fin N) (Fin N) ℂ) (x y:ColorWord N m) (z:ℂ) :
    (pencil A x y).eval z=tensorPower (shift A z) x y := by
  simp only [pencil,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_C,
    apply_ite,Polynomial.eval_X,Polynomial.eval_zero,shift,tensorPower,Matrix.of_apply,
    Matrix.add_apply,Matrix.scalar_apply,Matrix.diagonal_apply]

def commPencil {N m:ℕ} (T:ColorTensor N m) (A:Matrix (Fin N) (Fin N) ℂ)
    (x y:ColorWord N m) : ℂ[X] :=
  (∑v:ColorWord N m,Polynomial.C (T x v)*pencil A v y)-
    (∑v:ColorWord N m,pencil A x v*Polynomial.C (T v y))

lemma eval_commPencil {N m:ℕ} (T:ColorTensor N m) (A:Matrix (Fin N) (Fin N) ℂ)
    (x y:ColorWord N m) (z:ℂ) :
    (commPencil T A x y).eval z=
      ((T*tensorPower (m:=m) (shift A z)):ColorTensor N m) x y-
      ((tensorPower (m:=m) (shift A z)*T):ColorTensor N m) x y := by
  simp only [commPencil,Polynomial.eval_sub,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,eval_pencil,Matrix.mul_apply]

def centralizesGL {N m:ℕ} (T:ColorTensor N m) : Prop :=
  ∀A:Matrix (Fin N) (Fin N) ℂ,A.det≠0→T*tensorPower A=tensorPower A*T

theorem GL_implies_all {N m:ℕ} (T:ColorTensor N m) (H:centralizesGL T) :
    centralizesAll T := by
  intro A
  ext x y
  have Hdet:∀z:ℂ,¬Polynomial.IsRoot (-A).charpoly z→(shift A z).det≠0 := by
    intro z hz
    have E:=Matrix.eval_charpoly (-A) z
    rw [sub_neg_eq_add,add_comm] at E
    exact (show ((-A).charpoly).eval z≠0 from hz) ∘ (fun J=>E.trans J)
  have F := Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero
  have I:Set.Infinite {z:ℂ | ¬Polynomial.IsRoot (-A).charpoly z} := F.infinite_compl
  have P : commPencil T A x y=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply I.mono
    intro z hz
    change (commPencil T A x y).eval z=0
    rw [eval_commPencil,H (shift A z) (Hdet z hz),sub_self]
  have E:=congrArg (Polynomial.eval (0:ℂ)) P
  rw [eval_commPencil,Polynomial.eval_zero] at E
  have S:shift A 0=A := by simp [shift,Matrix.scalar_apply]
  rw [S] at E
  exact sub_eq_zero.mp E

lemma perm_left_read {N m:ℕ} (π:Equiv.Perm (Fin m)) (A:Matrix (Fin N) (Fin N) ℂ) (x y:ColorWord N m) :
    ((permMatrix π*tensorPower (m:=m) A):ColorTensor N m) x y=tensorPower A (x∘π.symm) y := by
  rw [Matrix.mul_apply,sum_eq_single (x∘π.symm)]
  · have E:x=(x∘π.symm)∘π := by funext i;simp [Function.comp_def]
    simp only [permMatrix,Matrix.of_apply,if_pos E,one_mul]
  · intro z _ H
    have E:x≠z∘π := by
      intro C
      apply H
      funext i
      have E:=congrFun C (π.symm i)
      simpa [Function.comp_def] using E.symm
    simp only [permMatrix,Matrix.of_apply,if_neg E,zero_mul]
  · simp

lemma perm_right_read {N m:ℕ} (π:Equiv.Perm (Fin m)) (A:Matrix (Fin N) (Fin N) ℂ) (x y:ColorWord N m) :
    ((tensorPower (m:=m) A*permMatrix π):ColorTensor N m) x y=tensorPower A x (y∘π) := by
  rw [Matrix.mul_apply,sum_eq_single (y∘π)]
  · simp [permMatrix]
  · intro z _ H
    simp [permMatrix,H]
  · simp

theorem permutation_centralizes {N m:ℕ} (π:Equiv.Perm (Fin m)) :
    centralizesAll (permMatrix (N:=N) π) := by
  intro A
  ext x y
  rw [perm_left_read,perm_right_read]
  simp only [tensorPower,Matrix.of_apply,Function.comp_apply]
  symm
  simpa [Function.comp_def] using Equiv.prod_comp π (fun i:Fin m=>A (x (π.symm i)) (y i))

theorem stable_GL_centralizer {N m:ℕ} (h:m≤N) (T:ColorTensor N m) (H:centralizesGL T) :
    T=∑π:Equiv.Perm (Fin m),seedCoeff h T π • permMatrix π :=
  stable_centralizer_span h T (GL_implies_all T H)

#print axioms GL_implies_all
#print axioms permutation_centralizes
#print axioms stable_GL_centralizer
end AdS5CFT4.SUSY.StableColor
