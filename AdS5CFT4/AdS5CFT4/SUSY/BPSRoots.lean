import AdS5CFT4.SUSY.SuperTranslations
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Module

/-! # The compact-energy bound from actual psu(2,2|4) odd root matrices
The positive and negative twistor indices here use the compact basis obtained by (u,v)↦(u+v,u-v).
Eight selected complex odd roots are paired with their radial adjoints. Their
anticommutators sum to 4(E-J), where E is compact conformal energy and J is
the SO(2) R charge whose fundamental weights are (+1/2,+1/2,-1/2,-1/2).
The real QFT positivity argument is separate; these are exact matrices. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.BPS
open scoped Matrix
open SharedGrading

abbrev IX := T4 ⊕ F4
abbrev Roots := Fin 2 × (Fin 2 × Fin 2)

def compactH : TMat := Matrix.fromBlocks (1:Bispinor) 0 0 (-1)
def changeBasis : TMat := Matrix.fromBlocks (1:Bispinor) 1 1 (-1)
theorem frame_intertwines : changeBasis*H=compactH*changeBasis := by
  simp [compactH,changeBasis,H,Matrix.fromBlocks_multiply]
theorem frame_invertible : changeBasis*changeBasis=(2:ℂ) • (1:TMat) := by
  simp [changeBasis,Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one,
    Matrix.fromBlocks_add,Matrix.fromBlocks_smul,two_smul]

def tP (i : Fin 2) : IX := .inl (.inl i)
def tM (i : Fin 2) : IX := .inl (.inr i)
def fP (i : Fin 2) : IX := .inr (Fin.castAdd 2 i)
def fM (i : Fin 2) : IX := .inr (Fin.natAdd 2 i)
def diagEntry (i : IX) : SMat := Matrix.single i i 1

def energy : SMat := (1/2:ℂ) • ∑ i:Fin 2, (diagEntry (tP i)-diagEntry (tM i))
def charge : SMat := (1/2:ℂ) • ∑ j:Fin 2, (diagEntry (fP j)-diagEntry (fM j))

def ts (a : Roots) : IX := if a.1=0 then tP a.2.1 else tM a.2.1
def fs (a : Roots) : IX := if a.1=0 then fM a.2.2 else fP a.2.2
def sg (a : Roots) : ℂ := if a.1=0 then 1 else -1
def raising (a : Roots) : SMat := Matrix.single (ts a) (fs a) 1
def partner (a : Roots) : SMat := sg a • Matrix.single (fs a) (ts a) (1:ℂ)
def ac (a : Roots) : SMat := superBracket true true (raising a) (partner a)

theorem ac_formula (a : Roots) : ac a=sg a • (diagEntry (ts a)+diagEntry (fs a)) := by
  simp [ac,superBracket,raising,partner,Matrix.mul_smul,Matrix.smul_mul,diagEntry,smul_add]

/-- The factor four, the Cartan energies, and the chosen eight adjoint pairs
are obtained from fundamental 8×8 matrix anticommutators. No inequality is an input. -/
theorem compact_cartan_sum : ∑ a : Roots, ac a = (4:ℂ) • (energy-charge) := by
  simp only [Roots,Fintype.sum_prod_type,Fin.sum_univ_two,ac_formula,energy,charge]
  norm_num [ts,fs,sg,smul_sub,smul_smul]
  module

theorem number_of_pairs : Fintype.card Roots=8 := by norm_num [Roots]

#print axioms compact_cartan_sum
#print axioms frame_intertwines
end AdS5CFT4.SUSY.Super.BPS
