import AdS5CFT4.SUSY.CompactSU2LadderInsertion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Selected actual one-loop radial evolution of the protected
charge-two insertion. Input normalization γ=λ H/(8π²) is the
previous physical source convention; no higher-loop eigenstates or
OPE coefficients are assumed. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def classicalD:Op 2:=NB 2+(3/2:ℂ) • NF 2
def oneLoopD(lam:ℝ):Op 2:=classicalD+((lam/(8*Real.pi^2):ℝ):ℂ) • H 2

def classicalEnergy(s:Fin 4)(k:ℕ):ℝ:=
  2*(k:ℝ)+(![0,5/2,4,9/2]:Fin 4→ℝ) s
def oneLoopEnergy(lam:ℝ)(s:Fin 4)(k:ℕ):ℝ:=
  classicalEnergy s k+(lam/(8*Real.pi^2))*(energy s k).re

lemma classicalD_occupation:classicalD=(3/2:ℂ) • occupation-(5:ℂ) • NB 2:=by
  unfold classicalD occupation
  module

theorem actual_classical_family(s:Fin 4)(k:ℕ):
    classicalD (physicalFamily s k)=(classicalEnergy s k:ℂ) • physicalFamily s k:=by
  rw [classicalD_occupation,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    actual_family_charge,actual_family_NB,smul_smul,smul_smul,←sub_smul]
  congr 1
  fin_cases s <;>norm_num [classicalEnergy,seedBosons,charge] <;>push_cast <;>ring

lemma energy_real(s:Fin 4)(k:ℕ):energy s k=((energy s k).re:ℂ):=by
  unfold energy
  split <;>simp

theorem actual_one_loop_family(lam:ℝ)(s:Fin 4)(k:ℕ):
    oneLoopD lam (unitFamily s k)=(oneLoopEnergy lam s k:ℂ) • unitFamily s k:=by
  unfold unitFamily oneLoopD oneLoopEnergy
  rw [map_smul,LinearMap.add_apply,LinearMap.smul_apply,actual_classical_family,actual_family_eigen,
    energy_real,smul_smul,←add_smul,smul_smul,smul_smul]
  congr 1
  push_cast
  simp only [Complex.ofReal_re]
  ring

def gap(lam:ℝ)(s:Fin 4):ℝ:=2+(if s.val<2 then 0 else lam/(2*Real.pi^2))

theorem actual_insertion_gap(lam:ℝ)(s:Fin 4)(k:ℕ):
    oneLoopEnergy lam s (k+1)-oneLoopEnergy lam s k=gap lam s:=by
  unfold oneLoopEnergy classicalEnergy energy gap
  split <;>simp [*] <;>push_cast <;>ring

/-- Literal propagated excited wave selected by the one nonzero
matrix element. The coefficient solves the one-loop radial equation
with external state energy subtracted. -/
def propagatedInsert(lam t:ℝ)(s:Fin 4)(k:ℕ):Mix 2:=
  (Real.exp (-t*(oneLoopEnergy lam s (k+1)-oneLoopEnergy lam s k)):ℂ) •
    unitInsert (unitFamily s k)

theorem actual_inserted_eigen(lam:ℝ)(s:Fin 4)(k:ℕ):
    (oneLoopD lam-(oneLoopEnergy lam s k:ℂ) • (1:Op 2))
      (unitInsert (unitFamily s k))=(gap lam s:ℂ) • unitInsert (unitFamily s k):=by
  rw [actual_insert_ladder]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_smul,
    actual_one_loop_family,smul_smul,←sub_smul]
  have h:=congrArg (fun x:ℝ=>(x:ℂ)) (actual_insertion_gap lam s k)
  push_cast at h
  rw [h,mul_comm (insertionCoeff s k:ℂ) (gap lam s:ℂ)]

theorem actual_insertion_radial(lam t:ℝ)(s:Fin 4)(k:ℕ):
    (gram (unitInsert (unitFamily s k)) (propagatedInsert lam t s k)).re=
      ladderCoeff s k/6*Real.exp (-t*gap lam s):=by
  unfold propagatedInsert
  rw [actual_insertion_gap,actual_insert_ladder,gram_smul_left,gram_smul_right,
    gram_smul_right,actual_unit_family_norm]
  simp only [Complex.star_def,Complex.conj_ofReal,mul_one,←Complex.ofReal_mul,Complex.ofReal_re]
  rw [←actual_insertion_squared]
  ring

#print axioms actual_one_loop_family
#print axioms actual_insertion_gap
#print axioms actual_inserted_eigen
#print axioms actual_insertion_radial
end AdS5CFT4.SUSY.CompactMixed
