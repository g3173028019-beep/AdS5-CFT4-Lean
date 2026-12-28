import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Matrix-coordinate normal-ordered one-loop operator

The input from four-dimensional perturbation theory is the differential operator
`D₂ = -(gYM²/(8π²)) :Tr([X,Z][∂X,∂Z]):` on the holomorphic two-scalar
subsector. Color entries, derivatives, traces and finite sums below are literal.
We strip the positive scalar prefactor; no loop integral is postulated as a theorem.
All indices in the proofs are finite and no large-rank limit is taken here. -/
namespace AdS5CFT4.Perturbative

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- False = X, true = Z. Entries of *both* adjoints are independent coordinates. -/
abbrev Coord (ι : Type*) := Bool × ι × ι
abbrev Pol (ι R : Type*) [CommRing R] := MvPolynomial (Coord ι) R
abbrev Mat (ι R : Type*) := Matrix ι ι R

noncomputable def letter (f : Bool) : Mat ι (Pol ι R) :=
  fun i j => MvPolynomial.X (f, i, j)

noncomputable def constMat (A : Mat ι R) : Mat ι (Pol ι R) :=
  fun i j => MvPolynomial.C (A i j)

/-- Matrix derivative convention: entry (i,j) differentiates the variable at (j,i). -/
noncomputable def part (f : Bool) (i j : ι) (p : Pol ι R) : Pol ι R :=
  MvPolynomial.pderiv (f, j, i) p

noncomputable def mpart (f : Bool) (i j : ι) (A : Mat ι (Pol ι R)) : Mat ι (Pol ι R) :=
  fun a b => part f i j (A a b)

theorem mpart_mul (f : Bool) (i j : ι) (A B : Mat ι (Pol ι R)) :
    mpart f i j (A * B) = mpart f i j A * B + A * mpart f i j B := by
  ext a b : 2
  simp only [mpart, part, Matrix.mul_apply, map_sum, MvPolynomial.pderiv_mul,
    Finset.sum_add_distrib, Matrix.add_apply]

theorem part_trace (f : Bool) (i j : ι) (A : Mat ι (Pol ι R)) :
    part f i j A.trace = (mpart f i j A).trace := by
  simp [part, mpart, Matrix.trace]

@[simp] theorem mpart_const (f : Bool) (i j : ι) (A : Mat ι R) :
    mpart f i j (constMat A) = 0 := by
  ext a b
  simp [mpart, part, constMat, MvPolynomial.pderiv_C]

@[simp] theorem mpart_single (f : Bool) (i j a b : ι) :
    mpart f i j (Matrix.single a b 1 : Mat ι (Pol ι R)) = 0 := by
  ext x y
  by_cases h : a = x ∧ b = y <;>
    simp [mpart, part, Matrix.single_apply, h, MvPolynomial.pderiv_one]

@[simp] theorem mpart_own (f : Bool) (i j : ι) :
    mpart f i j (letter f : Mat ι (Pol ι R)) = Matrix.single j i 1 := by
  ext a b
  simp [mpart, part, letter, Pi.single_apply, Matrix.single_apply, eq_comm]

@[simp] theorem mpart_other (f g : Bool) (h : g ≠ f) (i j : ι) :
    mpart f i j (letter g : Mat ι (Pol ι R)) = 0 := by
  ext a b
  simp [mpart, part, letter, Pi.single_apply, h, h.symm]

/-- Full color-contracted commutator of matrix derivatives, before multiplication
by the two output fields (normal ordering). -/
noncomputable def derivativeComm (p : Pol ι R) : Mat ι (Pol ι R) :=
  fun i k => ∑ j, (part false i j (part true j k p) - part true i j (part false j k p))

def comm (A B : Mat ι R) : Mat ι R := A * B - B * A

/-- Dimensionless one-loop operator, with its physical minus sign. -/
noncomputable def oneLoop (p : Pol ι R) : Pol ι R :=
  -((comm (letter false) (letter true)) * derivativeComm p).trace

/-- Single trace with its two marked slots independent. Other occurrences in a
longer word are held fixed while these two particular occurrences are hit. -/
noncomputable def singleMarked (A B : Mat ι R) : Pol ι R :=
  (letter false * constMat A * letter true * constMat B).trace

noncomputable def separateMarked (A B : Mat ι R) : Pol ι R :=
  (letter false * constMat A).trace * (letter true * constMat B).trace

theorem unit_trace (a b : ι) (c : R) (M : Mat ι R) :
    (Matrix.single a b c * M).trace = c * M b a := by
  simpa only [smul_eq_mul] using Matrix.trace_single_mul a b c M

theorem singleMarked_XZ (i j k l : ι) (A B : Mat ι R) :
    part false i j (part true k l (singleMarked A B)) =
      MvPolynomial.C (A i l * B k j) := by
  simp only [singleMarked, part_trace, mpart_mul, mpart_own, mpart_const,
    mpart_other true false (by decide), mpart_other false true (by decide), mpart_single,
    zero_mul, mul_zero, zero_add, add_zero, Matrix.single_mul_mul_single,
    one_mul, mul_one, unit_trace, constMat, map_mul]

theorem singleMarked_ZX (i j k l : ι) (A B : Mat ι R) :
    part true i j (part false k l (singleMarked A B)) =
      MvPolynomial.C (A k j * B i l) := by
  simp only [singleMarked, part_trace, mpart_mul, mpart_own, mpart_const,
    mpart_other true false (by decide), mpart_other false true (by decide), mpart_single,
    zero_mul, mul_zero, zero_add, add_zero, Matrix.single_mul_mul_single,
    one_mul, mul_one, unit_trace, constMat, map_mul]

theorem part_mul (f : Bool) (i j : ι) (a b : Pol ι R) :
    part f i j (a*b) = part f i j a * b + a * part f i j b :=
  MvPolynomial.pderiv_mul

@[simp] theorem part_C (f : Bool) (i j : ι) (c : R) :
    part f i j (MvPolynomial.C c : Pol ι R) = 0 := MvPolynomial.pderiv_C

theorem separateMarked_XZ (i j k l : ι) (A B : Mat ι R) :
    part false i j (part true k l (separateMarked A B)) =
      MvPolynomial.C (A i j * B k l) := by
  simp only [separateMarked, part_mul, part_trace, mpart_mul, mpart_own, mpart_const,
    mpart_other true false (by decide), mpart_other false true (by decide), mpart_single,
    zero_mul, mul_zero, zero_add, add_zero, Matrix.trace_zero, unit_trace, one_mul, constMat,
    map_mul, part_C]

theorem separateMarked_ZX (i j k l : ι) (A B : Mat ι R) :
    part true i j (part false k l (separateMarked A B)) =
      MvPolynomial.C (A k l * B i j) := by
  simp only [separateMarked, part_mul, part_trace, mpart_mul, mpart_own, mpart_const,
    mpart_other true false (by decide), mpart_other false true (by decide), mpart_single,
    zero_mul, mul_zero, zero_add, add_zero, Matrix.trace_zero, unit_trace, one_mul, constMat,
    map_mul, part_C]

/-- Both derivatives on one trace split it into two color loops. -/
theorem derivativeComm_split (A B : Mat ι R) :
    derivativeComm (singleMarked A B) =
      (MvPolynomial.C B.trace : Pol ι R) • constMat A - (MvPolynomial.C A.trace : Pol ι R) • constMat B := by
  apply Matrix.ext
  intro i k
  simp only [derivativeComm, singleMarked_XZ, singleMarked_ZX, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, constMat, Matrix.trace, Matrix.diag_apply,
    Finset.sum_sub_distrib, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_comm]

/-- Derivatives on different trace factors join them in both possible orders. -/
theorem derivativeComm_join (A B : Mat ι R) :
    derivativeComm (separateMarked A B) = constMat (comm A B) := by
  apply Matrix.ext
  intro i k
  simp only [derivativeComm, separateMarked_XZ, separateMarked_ZX, constMat, comm,
    Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul, Finset.sum_sub_distrib]
  simp only [mul_comm]

theorem oneLoop_marked_split (A B : Mat ι R) :
    oneLoop (singleMarked A B) =
      MvPolynomial.C A.trace * (comm (letter false) (letter true) * constMat B).trace -
      MvPolynomial.C B.trace * (comm (letter false) (letter true) * constMat A).trace := by
  simp only [oneLoop, derivativeComm_split, mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, neg_sub]

theorem oneLoop_marked_join (A B : Mat ι R) :
    oneLoop (separateMarked A B) =
      -(comm (letter false) (letter true) * constMat (comm A B)).trace := by
  rw [oneLoop, derivativeComm_join]

end AdS5CFT4.Perturbative

#print axioms AdS5CFT4.Perturbative.oneLoop_marked_split
#print axioms AdS5CFT4.Perturbative.oneLoop_marked_join
