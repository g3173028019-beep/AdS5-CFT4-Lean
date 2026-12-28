import AdS5CFT4.Moduli.D3BlackEinstein
/-! # Orthonormal Cartan curvature of the Euclidean planar D3 exterior
A nonradial orthonormal frame eᵢ is a multiple of a coordinate field.
Only one proper radial variable varies. No Weyl components, or quartic
contraction on the black background, are stipulated. -/
open Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.BlackStringCartan
abbrev I := Option (Fin 4)

def omega (q : Fin 4 → ℝ) : I→I→I→ℝ
  | some i,none,some j => if i=j then q i else 0
  | some i,some j,none => if i=j then -q i else 0
  | _,_,_ => 0

def bracket (q : Fin 4 → ℝ) : I→I→I→ℝ
  | none,some i,some j => if i=j then -q i else 0
  | some i,none,some j => if i=j then q i else 0
  | _,_,_ => 0

theorem metric_connection (q : Fin 4→ℝ) (a b c : I) :
    omega q a b c+omega q a c b=0 := by
  cases a <;> cases b <;> cases c <;>simp [omega] <;>split_ifs <;>simp_all

theorem torsion (q : Fin 4→ℝ) (a b c : I) :
    omega q a b c-omega q b a c=bracket q a b c := by
  cases a <;> cases b <;> cases c <;>simp [omega,bracket] <;>split_ifs <;>simp_all

def curv (q dq : Fin 4→ℝ) (a b c d : I) :=
  (if a=none then omega dq b d c else 0) - (if b=none then omega dq a d c else 0) +
  ∑ m, (omega q b d m*omega q a m c - omega q a d m*omega q b m c -
    bracket q a b m*omega q m d c)

/-- Sectional weights of a diagonal fiber curvature operator. -/
def sectionK (q dq : Fin 4→ℝ) : I→I→ℝ
  | none,some i | some i,none => -dq i-(q i)^2
  | some i,some j => if i=j then 0 else -q i*q j
  | _,_ => 0

def diagonal {ι : Type*} [DecidableEq ι] {R : Type*} [AddGroup R]
    (w : ι→ι→R) (a b c d : ι) : R :=
  (if a=c ∧ b=d then w a b else 0)-(if a=d ∧ b=c then w a b else 0)

/-- Full four-index Riemann tensor, from ∇ₐ∇ᵦ−∇ᵦ∇ₐ−∇_[a,b]. -/
theorem riemann (q dq : Fin 4→ℝ) (a b c d : I) :
    curv q dq a b c d=diagonal (sectionK q dq) a b c d := by
  cases a <;> cases b <;> cases c <;> cases d
  all_goals simp [curv,diagonal,sectionK,Fintype.sum_option,omega,bracket,
    mul_ite,ite_mul,sum_sub_distrib,sum_add_distrib,ite_neg,ite_and,eq_comm]
  all_goals repeat' split_ifs
  all_goals try subst_vars
  all_goals (try simp_all) <;>ring

#print axioms riemann
end AdS5CFT4.Localization.BlackStringCartan
