import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! # Shared associative supercommutator calculus
Exact source slice of the old AdS4CFT3/Orthosymplectic.lean, lines 14–27
(full source SHA-256 f6af8c2378c1124d0b69a339cac35edcb175ee19f530b6cdb1160c580eb23aae;
slice SHA-256 439469ea6bfe983ac4cd195a527c909790990e92768ac7de1ca684ba7e6a5430). Only the three dimension- and physics-independent
ring declarations are reproduced; the OSp geometry is not imported or asserted.
-/
namespace AdS5CFT4.SUSY.SharedGrading
def superBracket {A : Type*} [Ring A] (p q : Bool) (a b : A) : A :=
  if p && q then a*b+b*a else a*b-b*a

theorem super_antisymmetric {A : Type*} [Ring A] (p q : Bool) (a b : A) :
    superBracket p q a b = if p && q then superBracket q p b a else -superBracket q p b a := by
  cases p <;> cases q <;> simp [superBracket] <;> abel

/-- The signed derivation form is the super-Jacobi identity. -/
theorem super_Jacobi {A : Type*} [Ring A] (p q r : Bool) (a b c : A) :
    superBracket p (q.xor r) a (superBracket q r b c) =
      superBracket (p.xor q) r (superBracket p q a b) c +
      (if p && q then -superBracket q (p.xor r) b (superBracket p r a c)
       else superBracket q (p.xor r) b (superBracket p r a c)) := by
  cases p <;> cases q <;> cases r <;> simp [superBracket,Bool.xor] <;> noncomm_ring

#print axioms super_Jacobi
end AdS5CFT4.SUSY.SharedGrading
