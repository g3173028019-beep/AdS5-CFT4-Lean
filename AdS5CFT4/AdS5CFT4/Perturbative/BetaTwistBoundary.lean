import AdS5CFT4.Perturbative.BetaPlanarBonds
/-! # Arbitrary-length gauge of the real-beta color chain

The diagonal unitary acts on a word coefficient by q^(Σ j n_j), not
on the underlying gauge matrices. Local phases cancel on every bulk
bond and accumulate at the seam. Cyclic trace identification is separately
transported, so an untwisted spectrum at q^L=1 is not assumed in every
momentum sector.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.Beta
open scoped ComplexConjugate
open Finset

def nBit (x : Bool) : ℤ := if x then 1 else 0

def charge : Word → ℤ
  | [] => 0
  | x::v => nBit x+charge v

def moment : Word → ℤ
  | [] => 0
  | _::v => moment v+charge v

@[simp] theorem charge_append (u v : Word) : charge (u++v)=charge u+charge v := by
  induction u with
  | nil => simp [charge]
  | cons x u ih => simp [charge,ih,add_assoc]

theorem moment_append (u v : Word) :
    moment (u++v)=moment u+moment v+(u.length:ℤ)*charge v := by
  induction u with
  | nil => simp [moment]
  | cons x u ih =>
    simp only [List.cons_append,moment,charge_append,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

def phase (q : ℂ) (w : Word) : ℂ := q^moment w

theorem phase_nonzero (q : ℂ) (hq : q≠0) (w : Word) : phase q w≠0 :=
  zpow_ne_zero _ hq

theorem phase_unitary (q : ℂ) (hq : conj q*q=1) (w : Word) :
    conj (phase q w)*phase q w=1 := by
  rw [phase,map_zpow₀,←mul_zpow,hq,one_zpow]

theorem moment_bulk (u v : Word) (x y : Bool) :
    moment (u++y::x::v)-moment (u++x::y::v)=nBit x-nBit y := by
  simp only [moment_append,moment,charge]
  ring

theorem moment_seam (u : Word) (x y : Bool) :
    moment (x::(u++[y]))-moment (y::(u++[x]))=
      ((u.length:ℤ)+1)*(nBit y-nBit x) := by
  simp only [moment,charge_append,moment_append,charge]
  ring

theorem moment_cycle (x : Bool) (v : Word) :
    moment (v++[x])-moment (x::v)=((v.length:ℤ)+1)*nBit x-charge (x::v) := by
  simp only [moment_append,moment,charge]
  ring

theorem phase_div (q : ℂ) (hq : q≠0) (v w : Word) :
    phase q v / phase q w=q^(moment v-moment w) := by
  rw [phase,phase,zpow_sub₀ hq]

theorem bit_phase (q : ℂ) (hq : conj q*q=1) (x y : Bool) (h : x≠y) :
    q^(nBit y-nBit x) = if x then conj q else q := by
  have hn : q≠0 := by intro e; simp [e] at hq
  cases x <;> cases y <;> simp_all [nBit,zpow_neg]
  simpa only [one_div] using ((eq_div_iff hn).mpr hq).symm

/-- Entry of the conjugated hopping matrix (input pair x,y). -/
def transformedHop (q : ℂ) (x y : Bool) (input output : Word) : ℂ :=
  q^(nBit y-nBit x)*(phase q output/phase q input)

theorem bulk_hop (q : ℂ) (hq : q≠0) (u v : Word) (x y : Bool) :
    transformedHop q x y (u++x::y::v) (u++y::x::v)=1 := by
  rw [transformedHop,phase_div q hq,moment_bulk,←zpow_add₀ hq]
  rw [show nBit y-nBit x+(nBit x-nBit y)=0 by ring,zpow_zero]

theorem seam_hop (q : ℂ) (hq : q≠0) (u : Word) (x y : Bool) :
    transformedHop q x y (y::(u++[x])) (x::(u++[y]))=
      q^(((u.length:ℤ)+2)*(nBit y-nBit x)) := by
  rw [transformedHop,phase_div q hq,moment_seam,←zpow_add₀ hq]
  congr 1
  ring

theorem cyclic_phase (q : ℂ) (hq : q≠0) (x : Bool) (v : Word) :
    phase q (v++[x])/phase q (x::v)=
      q^(((v.length:ℤ)+1)*nBit x-charge (x::v)) := by
  rw [phase_div q hq,moment_cycle]

/-- Matrix coefficients on the actual word basis. Equal letters really
give zero, including both local diagonal and putative swap. -/
def bondEntry (q : ℂ) (x y : Bool) (input output target : Word) : ℂ :=
  if x=y then 0 else
    (if target=input then 1 else 0)-
      q^(nBit y-nBit x)*(if target=output then 1 else 0)

def conjugatedEntry (q : ℂ) (x y : Bool) (input output target : Word) : ℂ :=
  phase q target / phase q input * bondEntry q x y input output target

theorem conjugated_entry (q : ℂ) (hq : q≠0) (x y : Bool) (input output target : Word) :
    conjugatedEntry q x y input output target = if x=y then 0 else
      (if target=input then 1 else 0)-
        transformedHop q x y input output*(if target=output then 1 else 0) := by
  unfold conjugatedEntry bondEntry transformedHop
  have h := phase_nonzero q hq input
  by_cases e : x=y
  · simp [e]
  · simp only [if_neg e]
    by_cases A : target=input <;> by_cases B : target=output
    · subst target
      simp [B,phase_nonzero q hq]
    · subst target
      simp [B,h]
    · subst target
      simp [A,mul_comm]
    · simp [A,B]

theorem actual_bulk_entry (q : ℂ) (hq : q≠0) (u v : Word) (x y : Bool) (target : Word) :
    conjugatedEntry q x y (u++x::y::v) (u++y::x::v) target =
      bondEntry 1 x y (u++x::y::v) (u++y::x::v) target := by
  rw [conjugated_entry q hq,bulk_hop q hq,bondEntry]
  simp

theorem actual_seam_entry (q : ℂ) (hq : q≠0) (u : Word) (x y : Bool) (target : Word) :
    conjugatedEntry q x y (y::(u++[x])) (x::(u++[y])) target =
      bondEntry (q^((u.length:ℤ)+2)) x y (y::(u++[x])) (x::(u++[y])) target := by
  rw [conjugated_entry q hq,seam_hop q hq,bondEntry,←zpow_mul]

#print axioms phase_unitary
#print axioms actual_bulk_entry
#print axioms actual_seam_entry
#print axioms cyclic_phase
end AdS5CFT4.Perturbative.Beta
