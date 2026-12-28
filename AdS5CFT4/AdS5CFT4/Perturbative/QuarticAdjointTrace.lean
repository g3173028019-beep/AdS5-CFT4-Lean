import AdS5CFT4.Perturbative.AdjointBoxTraceless
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Actual fully symmetrized adjoint four-trace

For Hermitian fundamental generators T normalized by Tr(TᵃTᵇ)=δᵃᵇ/2,
the adjoint invariant is the fourfold symmetrized trace of their
commutator action. The cyclic first index is fixed and the other three
are symmetrized over all six permutations. We keep actual gl(N)
commutator insertion, whose loop equals its restriction to sl(N).
-/
noncomputable section
namespace AdS5CFT4.Perturbative.QuarticAdjoint
open Matrix
open AdjointBox
open scoped BigOperators
variable {N : ℕ}

def symLoop (A B C D : M N) : ℂ :=
  (loop A B C D+loop A B D C+loop A C B D+
    loop A C D B+loop A D B C+loop A D C B)/6

theorem physical_sym (A B C D : M N) :
    symLoop A B C D =
      (physicalLoop A B C D+physicalLoop A B D C+
       physicalLoop A C B D+physicalLoop A C D B+
       physicalLoop A D B C+physicalLoop A D C B)/6 := by
  simp only [symLoop,actual_restriction]

theorem insertion_add (A B : M N) :
    insertion (A+B)=insertion A+insertion B := by
  simp [insertion,lr,Matrix.add_kronecker,Matrix.kronecker_add]
  abel

theorem insertion_smul (c : ℂ) (A : M N) :
    insertion (c • A)=c • insertion A := by
  simp [insertion,lr,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_sub]

theorem insertion_center (c : ℂ) : insertion (c • (1:M N))=0 := by
  rw [insertion_smul]
  simp [insertion]

def unit (i j : Fin N) : M N := Matrix.single i j 1
def delta (i j : Fin N) : ℂ := if i=j then 1 else 0

theorem delta_comm (i j : Fin N) : delta i j=delta j i := by simp [delta,eq_comm]

theorem unit_trace (i j : Fin N) : (unit i j).trace=delta i j := by
  by_cases h:i=j
  · subst j
    simp [unit,delta,Matrix.trace_single_eq_same]
  · simp [unit,delta,h,Matrix.trace_single_eq_of_ne i j 1 h]

theorem unit_mul (i j k l : Fin N) :
    unit i j * unit k l = delta j k • unit i l := by
  by_cases h:j=k
  · subst k
    simp [unit,delta,Matrix.single_mul_single_same]
  · simp [unit,delta,h,Matrix.single_mul_single_of_ne _ _ _ _ h]

def slotDec : DecidableEq (Fin 4) := inferInstance

/-- Actual multilinearity on the four arbitrary color matrices. -/
def D (N : ℕ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 4 => M N) ℂ where
  toFun X := symLoop (X 0) (X 1) (X 2) (X 3)
  map_update_add' := by
    intro dec X a U V
    have E : dec = slotDec := Subsingleton.elim _ _
    subst dec
    fin_cases a <;> simp [symLoop,loop,insertion_add,add_mul,mul_add,Matrix.trace_add] <;> ring
  map_update_smul' := by
    intro dec X a c U
    have E : dec = slotDec := Subsingleton.elim _ _
    subst dec
    fin_cases a <;> simp [symLoop,loop,insertion_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul] <;> ring

theorem D_actual (X : Fin 4 → M N) :
    D N X=symLoop (X 0) (X 1) (X 2) (X 3) := rfl

theorem D_center (X : Fin 4 → M N) (a : Fin 4) (c : ℂ) :
    D N (Function.update X a (c • (1:M N)))=0 := by
  fin_cases a <;> simp [D_actual,symLoop,loop,insertion_smul,insertion]

def project (A : M N) : M N := A - (A.trace/N) • (1:M N)

theorem project_insertion (A : M N) : insertion (project A)=insertion A := by
  unfold project
  rw [sub_eq_add_neg,insertion_add,←neg_smul,insertion_center,add_zero]

theorem D_project (X : Fin 4 → M N) :
    D N (fun k=>project (X k))=D N X := by
  simp [D_actual,symLoop,loop,project_insertion]

#print axioms physical_sym
#print axioms D
#print axioms D_project
end AdS5CFT4.Perturbative.QuarticAdjoint
