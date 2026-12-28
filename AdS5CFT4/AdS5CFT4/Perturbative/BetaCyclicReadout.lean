import AdS5CFT4.Perturbative.BetaTwistBoundary
/-! # The conjugated entries read the original cyclic color operator

Each individual cut has an actual trace readout and survives arbitrary finite
superpositions. Cyclic invariance changes to a charge-dependent condition;
the seam twist becoming one does not undo this separate condition.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Beta
open MvPolynomial Finset
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem local_trace_read (q : ℂ) (hq : conj q*q=1) (u v : Word) (x y : Bool) :
    (localDensity q x ((y::v)++u) : Pol ι ℂ)=if x=y then 0 else
      obs (u++x::y::v)-C (q^(nBit y-nBit x))*obs (u++y::x::v) := by
  by_cases h : x=y
  · simp [localDensity,h]
  · simp only [List.cons_append,localDensity,if_neg h]
    rw [bit_phase q hq x y h]
    congr 1
    · simpa using (obs_rotate (ι:=ι) (R:=ℂ) (x::y::v) u)
    · congr 1
      simpa using (obs_rotate (ι:=ι) (R:=ℂ) (y::x::v) u)

theorem seam_trace_read (q : ℂ) (hq : conj q*q=1) (u : Word) (x y : Bool) :
    (localDensity q x (y::u) : Pol ι ℂ)=if x=y then 0 else
      obs (y::(u++[x]))-C (q^(nBit y-nBit x))*obs (x::(u++[y])) := by
  by_cases h : x=y
  · simp [localDensity,h]
  · simp only [localDensity,if_neg h]
    rw [bit_phase q hq x y h]
    have E1 : (obs (x::y::u) : Pol ι ℂ)=obs (y::(u++[x])) := obs_rotate [x] (y::u)
    have E2 : (obs (y::x::u) : Pol ι ℂ)=obs (x::(u++[y])) := obs_rotate [y] (x::u)
    rw [E1,E2]

/-- Any finitely supported collection of bond columns (including repeated
marked slots): conjugation distributes over the actual finite sum. -/
theorem finite_columns {A : Type*} (s : Finset A) (q : ℂ)
    (left right : A → Bool) (input output : A → Word) (weight : A → ℂ) (target : Word) :
    phase q target * (∑ a ∈ s, bondEntry q (left a) (right a) (input a) (output a) target*
      (weight a/phase q (input a))) =
      ∑ a ∈ s, conjugatedEntry q (left a) (right a) (input a) (output a) target*weight a := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold conjugatedEntry
  ring

def dressed (q : ℂ) (f : Word → ℂ) : Word → ℂ := fun w=> phase q w*f w

def cyclic (f : Word → ℂ) : Prop := ∀ x v, f (v++[x])=f (x::v)

def twistedCyclic (q : ℂ) (g : Word → ℂ) : Prop :=
  ∀ x v, g (v++[x])=
    q^(((v.length:ℤ)+1)*nBit x-charge (x::v))*g (x::v)

/-- Full physical cyclicity constraint after the same diagonal map. -/
theorem actual_cyclic_iff (q : ℂ) (hq : q≠0) (f : Word → ℂ) :
    cyclic f ↔ twistedCyclic q (dressed q f) := by
  unfold cyclic twistedCyclic
  constructor
  · intro H x v
    unfold dressed
    rw [H x v,←cyclic_phase q hq,←mul_assoc,div_mul_cancel₀ _ (phase_nonzero q hq (x::v))]
  · intro H x v
    specialize H x v
    unfold dressed at H
    rw [←cyclic_phase q hq] at H
    rw [←mul_assoc,div_mul_cancel₀ _ (phase_nonzero q hq (x::v))] at H
    exact mul_left_cancel₀ (phase_nonzero q hq (v++[x])) H

#print axioms local_trace_read
#print axioms seam_trace_read
#print axioms finite_columns
#print axioms actual_cyclic_iff
end AdS5CFT4.Perturbative.Beta
