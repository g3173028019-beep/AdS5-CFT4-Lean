import AdS5CFT4.Perturbative.SL21SparseAction
import Mathlib.Data.Rat.Defs

/-! Scalar rational evaluation of the 64 actual site assignments
per input. The exact rational evaluator is proved equal to
the preceding physical angular coefficients before using kernel
decidable reduction, never native_decide or an assumed matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.SL21
open Complex Finset HarmonicCut

def harmonicRat(n:ℕ):ℚ:=∑ j∈range n,1/((j:ℚ)+1)

theorem harmonicRat_real(n:ℕ):(harmonicRat n:ℝ)=harmonic n:=by
  unfold harmonicRat harmonic
  push_cast
  rfl

def angularRat(a b c:ℕ):ℚ:=
  if a+b=0 then harmonicRat (c/2) else -((-1:ℚ)^a)*
    (((a+b)/2-1).factorial:ℚ)*(c/2).factorial/((a+b)/2+c/2).factorial

theorem angularRat_real(a b c:ℕ):(angularRat a b c:ℝ)=angularCoeff a b c:=by
  unfold angularRat angularCoeff
  split_ifs
  · exact harmonicRat_real _
  · push_cast
    rfl

def physicalBool(w:List Leg):Bool:=decide (siteCharge false w=2 ∧ siteCharge true w=2)

theorem physicalBool_true(w:List Leg):physicalBool w=true↔physical w:=by
  simp [physicalBool,physical]

def weightRat(s t:Bool)(y:Sites):ℚ:=
  angularRat (leftMoves (basisWord s t) y) (rightMoves (basisWord s t) y) (stay (basisWord s t) y)

theorem weightRat_eq(s t:Bool)(y:Sites):(weightRat s t y:ℂ)=angularWeight s t y:=by
  unfold weightRat angularWeight
  dsimp only
  rw [←angularRat_real]
  norm_num

def pickedRat(s t S T:Bool)(y:Sites):ℚ:=
  if physicalBool (reassign (basisWord s t) y)=true ∧ y[4]?.getD false≠y[5]?.getD false ∧
      y[3]?.getD false=S ∧ y[2]?.getD false=T then
    if y[4]?.getD false then -(weightRat s t y) else weightRat s t y
  else 0

theorem pickedRat_eq(s t S T:Bool)(y:Sites):(pickedRat s t S T y:ℂ)=picked s t S T y:=by
  classical
  by_cases H:physical (reassign (basisWord s t) y) ∧ y[4]?.getD false≠y[5]?.getD false ∧
      y[3]?.getD false=S ∧ y[2]?.getD false=T
  · have P:physicalBool (reassign (basisWord s t) y)=true ∧ y[4]?.getD false≠y[5]?.getD false ∧
        y[3]?.getD false=S ∧ y[2]?.getD false=T:=(physicalBool_true _).mpr H.1 |> fun hp=>⟨hp,H.2⟩
    unfold pickedRat picked
    rw [if_pos P,if_pos H]
    split_ifs <;>push_cast <;>rw [weightRat_eq]
  · have P:¬(physicalBool (reassign (basisWord s t) y)=true ∧ y[4]?.getD false≠y[5]?.getD false ∧
        y[3]?.getD false=S ∧ y[2]?.getD false=T):=by
      intro p
      exact H ⟨(physicalBool_true _).mp p.1,p.2⟩
    unfold pickedRat picked
    rw [if_neg P,if_neg H]
    norm_num

def entryRat(s t S T:Bool):ℚ:=((choices 6).map (pickedRat s t S T)).sum

theorem entryRat_eq(s t S T:Bool):(entryRat s t S T:ℂ)=entry s t S T:=by
  unfold entryRat entry
  generalize choices 6 = l
  induction l with
  | nil=>simp
  | cons y l ih=>simp [ih,pickedRat_eq]

/-- This is a claimed table to be checked by the exact original
64-assignment scalar evaluator, not a table used as the action. -/
def tableRat(s t S T:Bool):ℚ:=
  if !s && !t then if !S && !T then 2 else if !S && T then -1/2 else if S && !T then 1/2 else 0
  else if !s && t then if !S && !T then -1 else if !S && T then 3/2 else if S && !T then 1/2 else 1
  else if s && !t then if !S && !T then 1 else if !S && T then 1/2 else if S && !T then 3/2 else -1
  else if !S && !T then 0 else if !S && T then 1/2 else if S && !T then -1/2 else 2

theorem rational_table(s t S T:Bool):entryRat s t S T=tableRat s t S T:=by
  cases s <;>cases t <;>cases S <;>cases T <;>decide +kernel

theorem actual_table(s t S T:Bool):entry s t S T=(tableRat s t S T:ℂ):=by
  rw [←entryRat_eq,rational_table]

theorem original_action_table(s t:Bool):
    action (basisWord s t)=
      (tableRat s t false false:ℂ) • basisState false false+
      (tableRat s t false true:ℂ) • basisState false true+
      (tableRat s t true false:ℂ) • basisState true false+
      (tableRat s t true true:ℂ) • basisState true true:=by
  rw [expansion]
  simp_rw [actual_table]

#print axioms actual_table
#print axioms original_action_table
end AdS5CFT4.Perturbative.HarmonicCut.SL21
