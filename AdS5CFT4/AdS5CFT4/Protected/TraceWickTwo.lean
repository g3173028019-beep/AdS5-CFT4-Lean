import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Two-letter holomorphic traces of a complex adjoint
The input covariance is the unit-normalized color propagator for an independent complex
matrix: ⟨Z_ij (Z_kl)*⟩ = δ_ik δ_jl. There are two mixed pairings, no holomorphic pairings.
The definitions below sum the actual propagators, not a prescribed Gram matrix.
The result is a free Gaussian Wick evaluation, not an interacting nonrenormalization theorem.
-/

namespace AdS5CFT4.Protected

open scoped BigOperators

inductive Wiring where
  | separate -- (Tr Z)²
  | joined   -- Tr(Z²)
  deriving DecidableEq, Fintype

namespace Wiring

def tail {n : ℕ} (w : Wiring) (i j : Fin n) : Fin n :=
  match w with
  | .separate => i
  | .joined => j

noncomputable def operator {n : ℕ} (w : Wiring) (Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ i, ∑ j, Z i (w.tail i j) * Z j (w.tail j i)

theorem operator_separate {n} (Z : Matrix (Fin n) (Fin n) ℂ) :
    separate.operator Z = Z.trace ^ 2 := by
  simp [operator, tail, Matrix.trace, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem operator_joined {n} (Z : Matrix (Fin n) (Fin n) ℂ) :
    joined.operator Z = (Z ^ 2).trace := by
  simp [operator, tail, Matrix.trace, pow_two, Matrix.mul_apply]

end Wiring

/-- Color-space factor of the unit complex Wick propagator between a holomorphic coordinate
and the conjugate of a coordinate (the latter's indices are not transposed in this notation). -/
def color {n : ℕ} (i j k l : Fin n) : ℕ := if i = k then if j = l then 1 else 0 else 0

/-- First and second endpoints connect two separate row-labeled legs to their specified
right-hand partners. No summation/intermediate large-N approximation has yet been made. -/
def directPair {n : ℕ} (u v : Wiring) (i j k l : Fin n) : ℕ :=
  color i (u.tail i j) k (v.tail k l) * color j (u.tail j i) l (v.tail l k)

theorem directPair_kronecker {n} (u v : Wiring) (i j k l : Fin n) :
    directPair u v i j k l =
      if k = i then if l = j then if u.tail i j = v.tail i j ∧
        u.tail j i = v.tail j i then 1 else 0 else 0 else 0 := by
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l
      by_cases h : u.tail i j = v.tail i j <;> simp [directPair, color, h]
    · simp [directPair, color, hl, Ne.symm hl]
  · simp [directPair, color, hk, Ne.symm hk]

/-- The two bijections between two holomorphic and two antiholomorphic field insertions. -/
def wickGram (n : ℕ) (u v : Wiring) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    (directPair u v i j k l + directPair u v i j l k)

theorem wickGram_reduce (n : ℕ) (u v : Wiring) :
    wickGram n u v =
      ∑ i : Fin n, ∑ j : Fin n, 2 * (if u.tail i j = v.tail i j ∧
        u.tail j i = v.tail j i then 1 else 0) := by
  classical
  unfold wickGram
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [directPair_kronecker, Finset.sum_add_distrib]
  by_cases h : u.tail i j = v.tail i j ∧ u.tail j i = v.tail j i <;> simp [h]

/-- The exact raw finite-color Gram in the ordered trace basis, including exchange
contractions. A crossed/separate mismatch forces coincident colors. -/
theorem wickGram_exact (n : ℕ) (u v : Wiring) :
    wickGram n u v = if u = v then 2*n^2 else 2*n := by
  rw [wickGram_reduce]
  cases u <;> cases v <;>
    simp [Wiring.tail, eq_comm, pow_two] <;> ring

/-- Linear combinations a(Tr Z)² + bTr(Z²), in that order. -/
structure Trace2 where
  double : ℂ
  single : ℂ

noncomputable def Trace2.eval {n} (q : Trace2) (Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  q.double * Wiring.separate.operator Z + q.single * Wiring.joined.operator Z

/-- Sesquilinear extension of the raw propagator evaluation. -/
noncomputable def Trace2.pair (n : ℕ) (q r : Trace2) : ℂ :=
    q.double * star r.double * wickGram n .separate .separate +
    q.double * star r.single * wickGram n .separate .joined +
    q.single * star r.double * wickGram n .joined .separate +
    q.single * star r.single * wickGram n .joined .joined

theorem Trace2.pair_exact (n : ℕ) (q r : Trace2) :
    q.pair n r =
      2*(n:ℂ)^2*(q.double * star r.double + q.single * star r.single) +
      2*n*(q.double * star r.single + q.single * star r.double) := by
  simp [Trace2.pair, wickGram_exact]
  ring

/-- The symmetric and exterior two-box Schur polynomials by the S₂ character table.
For rank one the exterior operator is null. -/
noncomputable def schurSym2 : Trace2 := ⟨1/2, 1/2⟩
noncomputable def schurAlt2 : Trace2 := ⟨1/2, -(1/2)⟩
def twiceTrace1 : Trace2 := ⟨1,0⟩

theorem schur2_exact (n : ℕ) :
    schurSym2.pair n schurSym2 = n*((n:ℂ)+1) ∧
    schurAlt2.pair n schurAlt2 = n*((n:ℂ)-1) ∧
    schurSym2.pair n schurAlt2 = 0 ∧ schurAlt2.pair n schurSym2 = 0 := by
  simp [Trace2.pair_exact, schurSym2, schurAlt2]
  ring_nf
  norm_num

/-- The extremal three-point color coefficients ⟨Tr Z Tr Z, χ₂⟩. -/
theorem extremal_1_1_2 (n : ℕ) :
    twiceTrace1.pair n schurSym2 = n*((n:ℂ)+1) ∧
    twiceTrace1.pair n schurAlt2 = n*((n:ℂ)-1) := by
  simp [Trace2.pair_exact, schurSym2, schurAlt2, twiceTrace1]
  ring_nf
  norm_num

/-- Orthogonal removal of the scalar matrix component in a finite color space. -/
noncomputable def tracelessPart {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :=
  Z - (Z.trace / (n:ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)

theorem tracelessPart_trace {n : ℕ} (hn : n ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ) :
    (tracelessPart Z).trace = 0 := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  simp [tracelessPart, Matrix.trace_sub, Matrix.trace_smul, div_mul_cancel₀ _ h]

noncomputable def tracelessTrace2 (n : ℕ) : Trace2 := ⟨-(n:ℂ)⁻¹,1⟩

/-- This is the literal matrix trace of the square of the traceless adjoint. The U(1)
mode has not simply been discarded by setting a Gram entry to zero. -/
theorem tracelessTrace2_eval {n : ℕ} (hn : n ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ) :
    (tracelessTrace2 n).eval Z = ((tracelessPart Z)^2).trace := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  simp [Trace2.eval, tracelessTrace2, Wiring.operator_separate, Wiring.operator_joined,
        tracelessPart, pow_two, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
        Matrix.trace_sub, Matrix.trace_smul]
  field_simp
  ring

theorem tracelessTrace2_gram (n : ℕ) (hn : n ≠ 0) :
    (tracelessTrace2 n).pair n (tracelessTrace2 n) = 2*((n:ℂ)^2-1) ∧
    (tracelessTrace2 n).pair n twiceTrace1 = 0 := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  constructor <;> simp [Trace2.pair_exact, tracelessTrace2, twiceTrace1] <;> field_simp <;> ring

end AdS5CFT4.Protected

#print axioms AdS5CFT4.Protected.wickGram_exact
#print axioms AdS5CFT4.Protected.schur2_exact
#print axioms AdS5CFT4.Protected.extremal_1_1_2

#print axioms AdS5CFT4.Protected.tracelessTrace2_eval
#print axioms AdS5CFT4.Protected.tracelessTrace2_gram
