import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # A short protected multiplet requires genuinely dynamic spin-chain mixing

Take the singlets of the physical planar su(2|3) chain at bare energy 3:
F = εαβ Tr(ψαψβ) (two fermions), B = εabc Tr(φaφbφc) (three bosons).
Use Beisert hep-th/0310252 Eq.(3.37), Table 1, with α₁=1, α₃=β₁=β₂=0.
The planar cyclic flavor Wick sum, graded permutation and indicated
length-changing local vertices are physical input. We evaluate actual signed
rooted placements rather than assign a 2×2 mixing matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DynamicShort
open Finset Real
open scoped BigOperators
set_option linter.unusedSimpArgs false

abbrev F2 := Fin 2 → Fin 2 → ℝ
abbrev B3 := Fin 3 → Fin 3 → Fin 3 → ℝ

def eps2 : F2 := fun a b=>if a=b then 0 else if a=0 then 1 else -1
def eps3 : B3 := fun a b c =>
  if a=b ∨ a=c ∨ b=c then 0
  else if (a=0 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=0) then 1 else -1

/-- The cyclic *rooted* Wick readouts contain a minus for the two-fermion
rotation and no minus for the scalar rotations. -/
def cycF (f:F2) : F2 := fun a b=>f a b-f b a
def cycB (f:B3) : B3 := fun a b c=>f a b c+f b c a+f c a b

theorem antisymF (a b:Fin 2) : eps2 b a= -eps2 a b := by
  fin_cases a <;> fin_cases b <;> norm_num [eps2]
theorem trans12B (a b c:Fin 3) : eps3 b a c= -eps3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [eps3]
theorem trans23B (a b c:Fin 3) : eps3 a c b= -eps3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [eps3]
theorem trans13B (a b c:Fin 3) : eps3 c b a= -eps3 a b c := by
  rw [trans12B b c a,trans23B b a c,trans12B a b c,neg_neg]
theorem cyclicB (a b c:Fin 3) : eps3 b c a=eps3 a b c := by
  rw [trans23B b a c,trans12B a b c,neg_neg]

theorem cycF_eps (a b:Fin 2) : cycF eps2 a b=2*eps2 a b := by rw [cycF,antisymF a b];ring
theorem cycB_eps (a b c:Fin 3) : cycB eps3 a b c=3*eps3 a b c := by
  unfold cycB
  rw [cyclicB b c a,cyclicB a b c]
  ring

theorem epsF_mass : ∑ a:Fin 2,∑ b:Fin 2,(eps2 a b)^2=2 := by
  norm_num [eps2,Fin.sum_univ_two]
theorem epsB_mass : ∑ a:Fin 3,∑ b:Fin 3,∑ c:Fin 3,(eps3 a b c)^2=6 := by
  norm_num [eps3,Fin.sum_univ_three]

def gramF (f h:F2) := ∑ a:Fin 2,∑ b:Fin 2,f a b*cycF h a b
def gramB (f h:B3) := ∑ a:Fin 3,∑ b:Fin 3,∑ c:Fin 3,f a b c*cycB h a b c
theorem gram_short : gramF eps2 eps2=4 ∧ gramB eps3 eps3=18 := by
  unfold gramF gramB
  simp only [cycF_eps,cycB_eps]
  constructor
  · norm_num [eps2,Fin.sum_univ_two]
  · norm_num [eps3,Fin.sum_univ_three]

/-- H₂=∑(1−Pgraded), keeping both bonds on L=2 and the third cyclic
bond on L=3. These are the same local graded density on both lengths. -/
def H2F (f:F2) : F2 := fun a b=>2*(f a b+f b a)
def H2B (f:B3) : B3 := fun a b c=>3*f a b c-f b a c-f a c b-f c b a
theorem H2_F (a b:Fin 2) : H2F eps2 a b=0 := by rw [H2F,antisymF a b,add_neg_cancel,mul_zero]
theorem H2_B (a b c:Fin 3) : H2B eps3 a b c=6*eps3 a b c := by
  rw [H2B,trans12B a b c,trans23B a b c,trans13B a b c]
  ring

def c3 : ℝ := -1/Real.sqrt 2
def toB (f:F2) : B3 := fun a b c=>c3*eps3 a b c*
  (∑ α:Fin 2,∑ β:Fin 2,eps2 α β*cycF f α β)
def toF (h:B3) : F2 := fun α β=>c3*eps2 α β*
  (∑ a:Fin 3,∑ b:Fin 3,∑ c:Fin 3,eps3 a b c*cycB h a b c)

theorem H3_F (a b c:Fin 3) : toB eps2 a b c= -2*Real.sqrt 2*eps3 a b c := by
  change c3*eps3 a b c*gramF eps2 eps2=_
  rw [gram_short.1]
  have s:Real.sqrt 2≠0:=by positivity
  unfold c3
  field_simp [s]
  linear_combination 2*eps3 a b c*Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)

theorem H3_B (α β:Fin 2) : toF eps3 α β= -9*Real.sqrt 2*eps2 α β := by
  change c3*eps2 α β*gramB eps3 eps3=_
  rw [gram_short.2]
  have s:Real.sqrt 2≠0:=by positivity
  unfold c3
  field_simp [s]
  linear_combination 9*eps2 α β*Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)

/-- Table 1's distinct two-site contact, with *ordinary* flavor exchange,
not incorrectly replacing it by the same graded 1−P as H₂. -/
def H4F (f:F2) : F2 := fun a b=>3*(f a b-f b a)
def H4B (f:B3) : B3 := fun a b c=>
  3*((-2)*f a b c+3/2*(f b a c+f a c b)-1/2*(f b c a+f c a b))
theorem H4_F (a b:Fin 2) : H4F eps2 a b=6*eps2 a b := by
  rw [H4F,antisymF a b];ring
theorem H4_B (a b c:Fin 3) : H4B eps3 a b c= -18*eps3 a b c := by
  rw [H4B,trans12B a b c,trans23B a b c,cyclicB b c a,cyclicB a b c]
  ring

/-- An independent corrected *supercharge* on Tr(φ⁰ψ¹), not an assumed
eigenvector: Q⁰₀ at order zero replaces φ⁰ by ψ⁰, and Q₁ replaces ψ¹ by
ordered φᵇφᶜ with ε₀bc/√2. The scalar preceding ψ¹ has even parity.
Compare actual signed cyclic wave readouts with those of the singlets. -/
def Q0raw : F2 := fun α β=>if α=0 ∧ β=1 then 1 else 0
def Q1raw : B3 := fun a b c=>if a=0 then eps3 a b c/Real.sqrt 2 else 0
theorem Q0_descendant (α β:Fin 2) : cycF Q0raw α β=(cycF eps2 α β)/2 := by
  fin_cases α <;> fin_cases β <;> norm_num [cycF,Q0raw,eps2]
theorem Q1_descendant (a b c:Fin 3) :
    cycB Q1raw a b c=cycB eps3 a b c/(3*Real.sqrt 2) := by
  have s:Real.sqrt 2≠0:=by positivity
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [cycB,Q1raw,eps3,s] <;> field_simp [s]

end AdS5CFT4.Perturbative.DynamicShort
#print axioms AdS5CFT4.Perturbative.DynamicShort.H3_F
#print axioms AdS5CFT4.Perturbative.DynamicShort.H3_B
#print axioms AdS5CFT4.Perturbative.DynamicShort.Q1_descendant
#print axioms AdS5CFT4.Perturbative.DynamicShort.H4_F
