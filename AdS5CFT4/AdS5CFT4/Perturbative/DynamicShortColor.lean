import AdS5CFT4.Perturbative.DynamicShortCycle
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis

/-! # The scalar/fermion singlets are genuine finite-color trace operators

The minus cyclic rotation of the fermion trace is derived in an actual
exterior algebra of color entries. A finite rank-two probe proves that both
ε-traces are nonzero, rather than artifacts of a proposed graded word basis.
The interacting H₂/H₃/H₄ computation remains PLANAR. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DynamicShort
open Matrix Finset Complex
open scoped BigOperators
set_option linter.unusedSimpArgs false
abbrev GV := Fin 2 → ℂ
abbrev GA := ExteriorAlgebra ℂ GV

def basis (i:Fin 2) : GV := fun j=>if i=j then 1 else 0
def th (i:Fin 2) : GA := ExteriorAlgebra.ι ℂ (basis i)
def rem (i:Fin 2) : GA→ₗ[ℂ]GA := CliffordAlgebra.contractLeft (LinearMap.proj (R:=ℂ) (φ:=fun _ :Fin 2=>ℂ) i)

theorem th_pair_nonzero : th 0*th 1≠0 := by
  have H : rem 1 (rem 0 (th 0*th 1))=1 := by
    unfold rem th
    rw [CliffordAlgebra.contractLeft_ι_mul]
    simp [basis,CliffordAlgebra.contractLeft_ι]
  intro e
  rw [e,map_zero,map_zero] at H
  exact zero_ne_one H

variable {ι:Type*} [Fintype ι]
def fermMat (ψ:Fin 2→Matrix ι ι GV) (a:Fin 2) : Matrix ι ι GA :=
  fun i j=>ExteriorAlgebra.ι ℂ (ψ a i j)
def fermRead (ψ:Fin 2→Matrix ι ι GV) (a b:Fin 2) := (fermMat ψ a*fermMat ψ b).trace

theorem actual_graded_trace (ψ:Fin 2→Matrix ι ι GV) (a b:Fin 2) :
    fermRead ψ b a= -fermRead ψ a b := by
  simp only [fermRead,fermMat,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  have H (i j:ι):
      ExteriorAlgebra.ι ℂ (ψ b j i)*ExteriorAlgebra.ι ℂ (ψ a i j)=
        -(ExteriorAlgebra.ι ℂ (ψ a i j)*ExteriorAlgebra.ι ℂ (ψ b j i)) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  simp_rw [H,Finset.sum_neg_distrib]

def bosRead (φ:Fin 3→Matrix ι ι ℂ) (a b c:Fin 3) := (φ a*φ b*φ c).trace
theorem actual_bos_cyclic (φ:Fin 3→Matrix ι ι ℂ) (a b c:Fin 3) :
    bosRead φ a b c=bosRead φ c a b := by
  unfold bosRead;exact Matrix.trace_mul_cycle _ _ _

def Fread (ψ:Fin 2→Matrix ι ι GV) : GA :=
  ∑ a:Fin 2,∑ b:Fin 2,(eps2 a b:ℂ) • fermRead ψ a b
def Bread (φ:Fin 3→Matrix ι ι ℂ) : ℂ :=
  ∑ a:Fin 3,∑ b:Fin 3,∑ c:Fin 3,(eps3 a b c:ℂ)*bosRead φ a b c

theorem Fread_actual (ψ:Fin 2→Matrix ι ι GV) :
    Fread ψ=(2:ℂ) • fermRead ψ 0 1 := by
  unfold Fread
  norm_num [Fin.sum_univ_two,eps2,actual_graded_trace ψ 0 1] <;> module

theorem Bread_actual (φ:Fin 3→Matrix ι ι ℂ) :
    Bread φ=3*(bosRead φ 0 1 2-bosRead φ 0 2 1) := by
  unfold Bread
  norm_num [eps3,Fin.sum_univ_three]
  rw [actual_bos_cyclic φ 2 0 1,actual_bos_cyclic φ 1 2 0,
    actual_bos_cyclic φ 1 0 2,actual_bos_cyclic φ 2 1 0]
  ring

/-- Concrete rank-two witnesses use off-diagonal fermion matrices. -/
def fermProbe : Fin 2 → Matrix (Fin 2) (Fin 2) GV := fun a i j=>
  if a=0 ∧ i=0 ∧ j=1 then basis 0 else if a=1 ∧ i=1 ∧ j=0 then basis 1 else 0

theorem ferm_probe_traceless (a:Fin 2) : (fermMat fermProbe a).trace=0 := by
  fin_cases a <;> simp [fermMat,fermProbe,Matrix.trace,Fin.sum_univ_two]

theorem ferm_probe_pair : fermRead fermProbe 0 1=th 0*th 1 := by
  simp [fermRead,fermMat,fermProbe,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,th]
theorem Fread_nonzero : Fread fermProbe≠0 := by
  rw [Fread_actual,ferm_probe_pair]
  exact smul_ne_zero (by norm_num) th_pair_nonzero

def bosProbe (a:Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a=0 then !![0,1;0,0] else if a=1 then !![0,0;1,0] else !![1,0;0,-1]

theorem bos_probe_traceless (a:Fin 3) : (bosProbe a).trace=0 := by
  fin_cases a <;> norm_num [bosProbe,Matrix.trace,Fin.sum_univ_two]
theorem Bread_nonzero : Bread bosProbe=6 := by
  rw [Bread_actual]
  norm_num [bosRead,bosProbe,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two]

end AdS5CFT4.Perturbative.DynamicShort
#print axioms AdS5CFT4.Perturbative.DynamicShort.actual_graded_trace
#print axioms AdS5CFT4.Perturbative.DynamicShort.Fread_nonzero
#print axioms AdS5CFT4.Perturbative.DynamicShort.Bread_nonzero
