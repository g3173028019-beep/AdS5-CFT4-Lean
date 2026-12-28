import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Actual continuum two-step BMN resonance

Physical input: the one-loop continuum two-impurity Hamiltonian
of Beisert-Kristjansen-Plefka-Staudacher,
hep-th/0212269v3, eqs. (18),(19),(23),(26). The present selected
single/triple channel has integer modes n=2,l=1 and two vacuum
lengths 1/4. Its middle trace length is 3/4. The resolvent uses
E_initial-E_middle. Both equal-length vacuum-removal orderings
are counted in eq.(31); here first derive each ordered product
directly from (19), with no use of (31).
-/
noncomputable section
open Real
namespace AdS5CFT4.SUSY.BMNTripleResonance

def energy (r n : ℝ) := 4*π^2*n^2/r^2

def split (r s n m : ℝ) :=
  4*m*sin (π*n*s/r)^2/(sqrt r*sqrt (r-s)*(m-n*(r-s)/r))

def join (r s n m : ℝ) :=
  4*s*m*sin (π*m*s/(r+s))^2/(sqrt r*sqrt (r+s)*(m-n*(r+s)/r))

def gap (m : ℤ) := energy 1 2-energy (3/4) m

def reverseMode (l : ℝ) (m : ℤ) :=
  join (3/4) (1/4) m 2 * (gap m)⁻¹ * join (1/2) (1/4) l m

def forwardMode (l : ℝ) (m : ℤ) :=
  split (3/4) (1/4) m l * (gap m)⁻¹ * split 1 (1/4) 2 m

def core (m : ℤ) : ℝ :=
  (m:ℝ)*sin (π*(m:ℝ)/3)^2 / (((m:ℝ)-3/2)^3*((m:ℝ)+3/2))

def oppositeCore (m : ℤ) : ℝ :=
  (m:ℝ)*sin (π*(m:ℝ)/3)^2 / (((m:ℝ)^2-9/4)^2)

theorem integer_regular (m : ℤ) :
    (m:ℝ)-3/2≠0 ∧ (m:ℝ)+3/2≠0 := by
  constructor
  · intro H
    have A : (2:ℝ)*(m:ℝ)=3 := by linarith
    have B : 2*m=3 := by exact_mod_cast A
    omega
  · intro H
    have A : (2:ℝ)*(m:ℝ) = -3 := by linarith
    have B : 2*m = -3 := by exact_mod_cast A
    omega

theorem gap_regular (m:ℤ) : gap m≠0 := by
  have E : gap m = -(64*π^2/9)*((m:ℝ)-3/2)*((m:ℝ)+3/2) := by
    unfold gap energy
    ring
  rw [E]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (integer_regular m).1)
    (integer_regular m).2

theorem true_resonance : energy 1 2 = energy (1/2) 1 ∧
    energy 1 2 = energy (1/2) (-1) := by
  unfold energy
  constructor <;>ring

theorem reverse_read (m:ℤ) :
    reverseMode 1 m = (9/(32*sqrt (1/2)*π^2))*core m := by
  obtain ⟨P,Q⟩:=integer_regular m
  have hp:π≠0:=Real.pi_ne_zero
  have hu : sqrt (3/4:ℝ)≠0 := by positivity
  have hv : sqrt (1/2:ℝ)≠0 := by positivity
  have U := sq_sqrt (show (0:ℝ)≤3/4 by norm_num)
  have G : gap m = -(64*π^2/9)*((m:ℝ)-3/2)*((m:ℝ)+3/2) := by
    unfold gap energy;ring
  have A : π*(m:ℝ)*(1/4)/(1/2+1/4)=π*(m:ℝ)/3 := by ring
  have B : π*(2:ℝ)*(1/4)/(3/4+1/4)=π/2 := by ring
  have C : (2:ℝ)-(m:ℝ)*(3/4+1/4)/(3/4) = -(4/3)*((m:ℝ)-3/2) := by ring
  have D : (m:ℝ)-1*(1/2+1/4)/(1/2) = (m:ℝ)-3/2 := by ring
  unfold reverseMode join core
  rw [A,B,C,D,G,Real.sin_pi_div_two]
  norm_num [show (3/4:ℝ)+1/4=1 by norm_num,
    show (1/2:ℝ)+1/4=3/4 by norm_num]
  field_simp [P,Q,hp,hu,hv]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤4), Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  <;> ring

theorem forward_read (m:ℤ) :
    forwardMode 1 m = (9/(2*sqrt (1/2)*π^2))*core m := by
  obtain ⟨P,Q⟩:=integer_regular m
  have hp:π≠0:=Real.pi_ne_zero
  have hu : sqrt (3/4:ℝ)≠0 := by positivity
  have hv : sqrt (1/2:ℝ)≠0 := by positivity
  have U := sq_sqrt (show (0:ℝ)≤3/4 by norm_num)
  have G : gap m = -(64*π^2/9)*((m:ℝ)-3/2)*((m:ℝ)+3/2) := by
    unfold gap energy;ring
  have A : π*(m:ℝ)*(1/4)/(3/4)=π*(m:ℝ)/3 := by ring
  have B : π*(2:ℝ)*(1/4)/1=π/2 := by ring
  have C : (1:ℝ)-(m:ℝ)*(3/4-1/4)/(3/4) = -(2/3)*((m:ℝ)-3/2) := by ring
  have D : (m:ℝ)-2*(1-1/4)/1 = (m:ℝ)-3/2 := by ring
  unfold forwardMode split core
  rw [A,B,C,D,G,Real.sin_pi_div_two]
  norm_num [show (3/4:ℝ)-1/4=1/2 by norm_num,
    show (1:ℝ)-1/4=3/4 by norm_num]
  field_simp [P,Q,hp,hu,hv]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤4), Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  <;> ring

#print axioms true_resonance
#print axioms reverse_read
#print axioms forward_read
end AdS5CFT4.SUSY.BMNTripleResonance
