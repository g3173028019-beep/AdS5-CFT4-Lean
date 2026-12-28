import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! Vacuum-to-pair coefficient of the normally ordered canonical
complex scalar W†W. This finite vacuum-sector realization retains
every normal-ordered term; continuum invariant external normalization
and free Gaussian field quantization are explicit physical inputs.
No exact finite-dimensional CCR representation is asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open Finset Complex
open scoped BigOperators
abbrev PairVac:=Fin 2×Fin 2→ℂ
def pairVacuum:PairVac:=fun p=>if p.1=0 ∧ p.2=0 then 1 else 0
def aCreate(f:PairVac):PairVac:=fun p=>if p.1=1 then f (0,p.2) else 0
def bCreate(f:PairVac):PairVac:=fun p=>if p.2=1 then f (p.1,0) else 0
def aDestroy(f:PairVac):PairVac:=fun p=>if p.1=0 then f (1,p.2) else 0
def bDestroy(f:PairVac):PairVac:=fun p=>if p.2=0 then f (p.1,1) else 0
def normalPair(f:PairVac):PairVac:=
 aCreate (aDestroy f)+aCreate (bCreate f)+bDestroy (aDestroy f)+bCreate (bDestroy f)
theorem actual_pair_vacuum_image:
 normalPair pairVacuum=fun p=>if p.1=1 ∧ p.2=1 then 1 else 0:=by
 funext p
 rcases p with ⟨x,y⟩
 fin_cases x <;>fin_cases y <;>simp [normalPair,aCreate,bCreate,aDestroy,bDestroy,pairVacuum]
theorem actual_pair_amplitude:normalPair pairVacuum (1,1)=1:=by rw [actual_pair_vacuum_image];simp
def markedAmplitude{ι:Type*}[DecidableEq ι](r a b:ι):ℂ:=
 if a=r∧b=r then normalPair pairVacuum (1,1) else 0
def operatorAmplitude{ι:Type*}[Fintype ι][DecidableEq ι](a b:ι):ℂ:=∑r:ι,markedAmplitude r a b
theorem actual_color_amplitude{ι:Type*}[Fintype ι][DecidableEq ι](a b:ι):
 operatorAmplitude a b=if a=b then 1 else 0:=by
 unfold operatorAmplitude markedAmplitude
 simp only [actual_pair_amplitude]
 by_cases h:a=b
 · subst b
   rw [sum_eq_single a]
   · simp
   · intro r _ hr;simp [hr,Ne.symm hr]
   · intro H;exact (H (mem_univ a)).elim
 · rw [if_neg h]
   apply sum_eq_zero
   intro r _
   simp [show ¬(a=r∧b=r) from fun e=>h (e.1.trans e.2.symm)]
#print axioms actual_pair_vacuum_image
#print axioms actual_color_amplitude
end AdS5CFT4.Moduli.CoulombThreshold
