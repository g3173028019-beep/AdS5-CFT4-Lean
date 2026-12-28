import AdS5CFT4.Protected.MeasuredWick
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Double-line loops, evaluated from the actual U(N) Gaussian
No leading-color or distinct-color hypothesis. Each Wick bijection leaves one
independent color per orbit of its relative permutation, including fixed points. -/
noncomputable section
namespace AdS5CFT4.Protected.ColorLoops

open Finset
open scoped Classical
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord symCount traceFeature sewnPair)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace)
variable {N n : ℕ}

def loopPerm (s t p : TraceType n) : TraceType n := p⁻¹*t*p*s⁻¹
abbrev Orbits (p : TraceType n) := Quotient (Equiv.Perm.SameCycle.setoid p)

def cycles (p : TraceType n) : ℕ := Fintype.card (Orbits p)

def consistent (p : TraceType n) (u : Coloring N n) : Prop := ∀ i, u (p i) = u i

private theorem const_cycle {p : TraceType n} {u : Coloring N n} (h : consistent p u)
    {i j : Fin n} (hij : p.SameCycle i j) : u i = u j := by
  obtain ⟨m,rfl⟩ := hij.exists_nat_pow_eq
  clear hij
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, h]; exact ih

def coloringEquiv (N : ℕ) (p : TraceType n) :
    {u : Coloring N n // consistent p u} ≃ (Orbits p → Fin N) where
  toFun u := Quotient.lift u.1 (fun _ _ h => const_cycle u.2 h)
  invFun f := ⟨fun i => f (Quotient.mk _ i), fun i => congrArg f
      (Quotient.sound (show p.SameCycle (p i) i by simp; exact Equiv.Perm.SameCycle.rfl))⟩
  left_inv _ := rfl
  right_inv f := funext (fun x => Quotient.inductionOn x (fun _ => rfl))

theorem coloring_count (N : ℕ) (p : TraceType n) :
    (∑ u : Coloring N n, if consistent p u then (1:ℕ) else 0) = N^(cycles p) := by
  calc
    _ = Fintype.card {u : Coloring N n // consistent p u} := by simp [Fintype.card_subtype]
    _ = Fintype.card (Orbits p → Fin N) := Fintype.card_congr (coloringEquiv N p)
    _ = _ := by simp [cycles]

/-- Dividing out the right-hand row identifications fixes its coloring uniquely.
Its remaining column identifications impose exactly the orbit condition. -/
theorem matching_iff (s t p : TraceType n) (u v : Coloring N n) :
    edgeWord t v ∘ p = edgeWord s u ↔ v = u ∘ p.symm ∧ consistent (loopPerm s t p) u := by
  constructor
  · intro h
    have h₁ (i : Fin n) : v (p i) = u i := congrArg Prod.fst (congrFun h i)
    have h₂ (i : Fin n) : v (t (p i)) = u (s i) := congrArg Prod.snd (congrFun h i)
    have hv : v = u ∘ p.symm := by
      funext j
      simpa using h₁ (p.symm j)
    refine ⟨hv, fun j => ?_⟩
    rw [hv] at h₂
    simpa [loopPerm, Equiv.Perm.mul_apply] using h₂ (s.symm j)
  · rintro ⟨rfl,h⟩
    funext i
    apply Prod.ext
    · simp [edgeWord]
    · simpa [edgeWord, loopPerm, Equiv.Perm.mul_apply] using h (s i)

theorem single_match_sum (N : ℕ) (s t p : TraceType n) :
    (∑ u : Coloring N n, ∑ v : Coloring N n,
       if edgeWord t v ∘ p = edgeWord s u then (1:ℕ) else 0) = N^(cycles (loopPerm s t p)) := by
  rw [← coloring_count]
  apply Finset.sum_congr rfl
  intro u _
  simp_rw [matching_iff]
  by_cases h : consistent (loopPerm s t p) u <;> simp [h]

/-- Complete power-of-N expansion of the true Gaussian two-point color factor.
All coefficients of this finite polynomial count sewings, so all genera are retained. -/
theorem actual_loop_gram (s t : TraceType n) :
    Gaussian.inner (literalTrace (N:=N) s) (literalTrace (N:=N) t) =
      ∑ p : TraceType n, (N:ℂ)^(cycles (loopPerm s t p)) := by
  rw [MeasuredWick.measured_trace_pair]
  unfold sewnPair traceFeature symCount
  simp only [one_mul, Complex.ofReal_sum]
  conv_lhs =>
    enter [2, u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have h := single_match_sum N s t p
  exact_mod_cast h

end AdS5CFT4.Protected.ColorLoops
#print axioms AdS5CFT4.Protected.ColorLoops.coloring_count
#print axioms AdS5CFT4.Protected.ColorLoops.actual_loop_gram
