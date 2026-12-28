import Mathlib.Tactic
/-! # Actual free-letter BPS weights in four dimensions
Reconstructed from the recovered source fragment. The separately compiled
IndexSupercharge supplies the PSU anticommutator in its original compact
twistor basis; this module has no heavy protected-sector dependency.
The six scalar weights arise from sums on Λ²4 of the four half-angle
spin weights. The free letter spectrum and quantum numbers are input,
not a proof of nonperturbative Hilbert space existence. -/
open Finset
noncomputable section
namespace AdS5CFT4.SUSY.IndexQ
abbrev R3:=Fin 3→ℤ
def spinW(i:Fin 4):R3:=![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]] i
inductive Letter
  | scalar (i:Fin 3)(positive:Bool)
  | leftW (i:Fin 4)(up:Bool)
  | rightW (i:Fin 4)(up:Bool)
  | selfdual (m:Fin 3)
  | antiself (m:Fin 3)
  | derivative (left right:Bool)
deriving DecidableEq
structure Quantum where
  energy:ℤ
  left:ℤ
  right:ℤ
  r:R3
def sgn(b:Bool):ℤ:=if b then 1 else -1
def mag(m:Fin 3):ℤ:= ![-2,0,2] m
def quantum:Letter→Quantum
 | .scalar i b=>⟨2,0,0,Pi.single i (2*sgn b)⟩
 | .leftW i b=>⟨3,sgn b,0,-spinW i⟩
 | .rightW i b=>⟨3,0,sgn b,spinW i⟩
 | .selfdual m=>⟨4,mag m,0,0⟩
 | .antiself m=>⟨4,0,mag m,0⟩
 | .derivative a b=>⟨2,sgn a,sgn b,0⟩
def gap(j:Letter):ℤ:=let c:=quantum j;c.energy-2*c.left-∑i,c.r i
def survive:Letter→Bool
 | .scalar _ b=>b
 | .leftW i b=>b && (i != 0)
 | .rightW i _=>i==0
 | .selfdual m=>m==2
 | .antiself _=>false
 | .derivative l _=>l
theorem cohomology(j:Letter):0≤gap j ∧ (gap j=0 ↔ survive j=true):=by
  cases j with
  | scalar i b=>fin_cases i <;>cases b <;>decide
  | leftW i b=>fin_cases i <;>cases b <;>decide
  | rightW i b=>fin_cases i <;>cases b <;>decide
  | selfdual m=>fin_cases m <;>decide
  | antiself m=>fin_cases m <;>decide
  | derivative l r=>cases l <;>cases r <;>decide
def fermion:Letter→Bool
 | .leftW _ _=>true
 | .rightW _ _=>true
 | _=>false
theorem spin_sheet(j:Letter): (-1:ℂ)^((quantum j).r 0)=(if fermion j then -1 else 1):=by
  cases j with
  | scalar i b=>fin_cases i <;>cases b <;>norm_num [quantum,sgn,fermion,Pi.single_apply]
  | leftW i b=>fin_cases i <;>cases b <;>norm_num [quantum,spinW,fermion]
  | rightW i b=>fin_cases i <;>cases b <;>norm_num [quantum,spinW,fermion]
  | selfdual m=>fin_cases m <;>norm_num [quantum,fermion]
  | antiself m=>fin_cases m <;>norm_num [quantum,fermion]
  | derivative l r=>cases l <;>cases r <;>norm_num [quantum,fermion]
theorem trace_spin(k:Fin 3):∑i:Fin 4,spinW i k=0:=by fin_cases k <;>decide
/-- For the three selfdual exterior-pair scalars 0∧i, the rotation charge is
a single unit on one plane, with doubled weights 2 e_i. -/
theorem exterior_plus (i j:Fin 3):spinW 0 j+spinW i.succ j=(Pi.single i (2:ℤ) : R3) j:=by
  fin_cases i <;>fin_cases j <;>decide
/-- Complementary exterior pairs yield the opposite weights. -/
theorem exterior_minus (i j:Fin 3):
    spinW (![2,1,1] i) j + spinW (![3,3,2] i) j= -(Pi.single i (2:ℤ) : R3) j:=by
  fin_cases i <;>fin_cases j <;>decide
#print axioms cohomology
#print axioms spin_sheet
#print axioms exterior_plus
#print axioms exterior_minus
end AdS5CFT4.SUSY.IndexQ
