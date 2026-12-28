import Mathlib

/-! Literal planar one-loop SU(2) defect tadpole source of
Buhl-Mortensen et al., arXiv:1611.04603, Eq.(6.15), specialized
to the nonprotected length-four scalar K. The dynamical propagator
coefficients in that equation are an external field-theory input.
Here both cyclic contractions, including seam, are measured on actual
arbitrary finite complex color matrices without a spectrum assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectKonishi
open Matrix Finset
variable {ι : Type*}[Fintype ι][DecidableEq ι]
abbrev M := Matrix ι ι ℂ

def tr4 (a b c d : M (ι:=ι)) : ℂ := (a*b*c*d).trace
def block : Fin 4 → Bool := ![false,false,true,true]
def alternating : Fin 4 → Bool := ![false,true,false,true]
def field (A B : M (ι:=ι)) (c : Bool) := if c then B else A
def K (A B : M (ι:=ι)) : ℂ := tr4 A A B B - tr4 A B A B

/-- Literal ordered contraction of neighboring equal-flavor fields,
rotating the finite trace so the remainder follows the deleted pair. -/
def amputate (A B : M (ι:=ι)) (w : Fin 4→Bool) (j : Fin 4) : ℂ :=
  if w j = w (j+1) then
    (field A B (w (j+2))*field A B (w (j+3))).trace else 0

/-- Literal commutator insertion at neighboring ordered fields. -/
def commBond (A B : M (ι:=ι)) (w : Fin 4→Bool) (j : Fin 4) : ℂ :=
  ((field A B (w j)*field A B (w (j+1)) -
    field A B (w (j+1))*field A B (w j))*
    field A B (w (j+2))*field A B (w (j+3))).trace

def amputated (A B : M (ι:=ι)) (w:Fin 4→Bool) : ℂ := ∑ j,amputate A B w j
def commuted (A B : M (ι:=ι)) (w:Fin 4→Bool) : ℂ := ∑ j,commBond A B w j

theorem trace_rotate (a b c d:M (ι:=ι)) : tr4 a b c d = tr4 b c d a := by
  unfold tr4
  rw [show a*b*c*d=a*(b*c*d) by noncomm_ring,Matrix.trace_mul_comm]

theorem trace_rotation_table (a b:M (ι:=ι)) :
    tr4 a b b a = tr4 a a b b ∧
    tr4 b b a a = tr4 a a b b ∧
    tr4 b a a b = tr4 a a b b ∧
    tr4 b a b a = tr4 a b a b := by
  have E:=trace_rotate a a b b
  have F:=trace_rotate a b b a
  have G:=trace_rotate b b a a
  exact ⟨E.symm,(E.trans F).symm,(E.trans (F.trans G)).symm,(trace_rotate a b a b).symm⟩

theorem block_amputated (a b:M (ι:=ι)) :
    amputated a b block = (a*a).trace+(b*b).trace := by
  norm_num [amputated,amputate,block,field,Fin.sum_univ_succ]
  <;> ring

theorem alternate_amputated (a b:M (ι:=ι)) :
    amputated a b alternating=0 := by
  norm_num [amputated,amputate,alternating,field,Fin.sum_univ_succ]

theorem block_commuted (a b:M (ι:=ι)) :
    commuted a b block=2*K a b := by
  obtain ⟨E,F,G,H⟩:=trace_rotation_table a b
  norm_num [commuted,commBond,block,field,Fin.sum_univ_succ,sub_mul,Matrix.trace_sub]
  unfold tr4 at E F G H
  simp only [E,F,G,H,K,tr4]
  ring

theorem alternate_commuted (a b:M (ι:=ι)) :
    commuted a b alternating= -4*K a b := by
  obtain ⟨E,F,G,H⟩:=trace_rotation_table a b
  norm_num [commuted,commBond,alternating,field,Fin.sum_univ_succ,sub_mul,Matrix.trace_sub]
  unfold tr4 at E F G H
  simp only [E,F,G,H,K,tr4]
  ring

theorem physical_amputation (a b:M (ι:=ι)) :
    amputated a b block-amputated a b alternating=(a*a).trace+(b*b).trace := by
  rw [block_amputated,alternate_amputated,sub_zero]

theorem physical_commutator (a b:M (ι:=ι)) :
    commuted a b block-commuted a b alternating=6*K a b := by
  rw [block_commuted,alternate_commuted]
  ring

#print axioms physical_amputation
#print axioms physical_commutator
end AdS5CFT4.Perturbative.DefectKonishi
