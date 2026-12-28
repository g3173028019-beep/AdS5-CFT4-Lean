import AdS5CFT4.Perturbative.BMNTopology
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.Submodule

/-! # Finite-color dimension of the cyclic two-impurity single-trace sector

Instead of assuming the cyclic words are linearly independent, evaluate them
on three colors and traceless matrices with variable diagonal parameter t.
The symmetric word with gaps r,J−r restricts to the polynomial tʳ+tᴶ⁻ʳ.
Ordinary coefficient extraction separates *all* cyclic words, including the
fixed midpoint with coefficient 2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Matrix
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralProbe (i j k : ι) (t : ℂ) : Mat ι ℂ :=
  Matrix.single i i t + Matrix.single j j 1 - Matrix.single k k (t+1)

theorem spectralProbe_traceless (i j k : ι) (t : ℂ) : (spectralProbe i j k t).trace=0 := by
  simp [spectralProbe]

theorem spectralProbe_power (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (t : ℂ) (r : ℕ) :
    probeX i j*(spectralProbe i j k t)^r = Matrix.single i j (1:ℂ) + Matrix.single j i (t^r) := by
  induction r with
  | zero => simp [probeX]
  | succ r ih =>
    rw [pow_succ,←Matrix.mul_assoc,ih]
    simp [spectralProbe,add_mul,mul_add,mul_sub,hij,hij.symm,hik,hjk,pow_succ,add_comm]

theorem spectralProbe_two (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (t : ℂ) (r s : ℕ) :
    readAt (probeX i j) (spectralProbe i j k t) (two r s) = t^r+t^s := by
  rw [eval_two,spectralProbe_power i j k hij hik hjk,spectralProbe_power i j k hij hik hjk]
  simp [mul_add,add_mul,hij,hij.symm,add_comm]

abbrev Gap (J : ℕ) := Fin (J/2+1)
def cyclicFrame (J : ℕ) (i : Gap J) : Pol ι ℂ := two i (J-i)
def testPoly (J : ℕ) (i : Gap J) : Polynomial ℂ := Polynomial.X^i.val+Polynomial.X^(J-i.val)

theorem unique_frame_coeff (J : ℕ) (a : Gap J → ℂ)
    (H : ∑ i, Polynomial.C (a i)*testPoly J i =0) (i : Gap J) : a i=0 := by
  have h := congrArg (fun p : Polynomial ℂ => p.coeff i.val) H
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_zero,testPoly,mul_add,Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X_pow] at h
  have E : (∑ j : Gap J, ((if i.val=j.val then a j else 0) +
      (if i.val=J-j.val then a j else 0))) =
      a i + (if i.val=J-i.val then a i else 0) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ n
      have neq : i.val≠j.val := fun eq => n (Fin.ext eq).symm
      have off : i.val≠J-j.val := by
        have A := i.isLt
        have B := j.isLt
        omega
      simp [neq,off]
    · simp
  rw [E] at h
  by_cases mid : i.val=J-i.val
  · simp only [if_pos mid] at h; exact (show (2:ℂ)≠0 by norm_num) |> fun nz => (mul_eq_zero.mp (by simpa [two_mul] using h : (2:ℂ) * a i=0)).resolve_left nz
  · simpa [mid] using h

/-- Even when all polynomial identities are tested only on traceless fields,
the coefficients of the half-range cyclic words are determined uniquely. -/
theorem physical_trace_separation (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (J : ℕ) (a : Gap J → ℂ) (H : ∀ X Z : Mat ι ℂ, X.trace=0 → Z.trace=0 →
      readAt X Z (∑ q, MvPolynomial.C (a q)*cyclicFrame J q) = 0) :
    ∀ q,a q=0 := by
  apply unique_frame_coeff J a
  apply Polynomial.funext
  intro t
  have h := H (probeX i j) (spectralProbe i j k t) (probe_traceless i j k hij).1
    (spectralProbe_traceless i j k t)
  simp only [map_sum,map_mul,cyclicFrame] at h
  simp_rw [spectralProbe_two i j k hij hik hjk] at h
  simp only [readAt,MvPolynomial.eval_C] at h
  simpa [Polynomial.eval_finsetSum,testPoly] using h

theorem cyclicFrame_independent (i j k : ι) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (J : ℕ) :
    LinearIndependent ℂ (cyclicFrame (ι:=ι) J) := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  apply physical_trace_separation i j k hij hik hjk J a
  intro X Z _ _
  have eq : (∑ q, MvPolynomial.C (a q)*cyclicFrame J q : Pol ι ℂ)=0 := by
    simpa [MvPolynomial.smul_eq_C_mul] using h
  rw [eq,map_zero]

def traceSpace (J : ℕ) : Submodule ℂ (Pol ι ℂ) := Submodule.span ℂ (Set.range (cyclicFrame J))

theorem any_two_mem (J r : ℕ) (hr : r≤J) : (two r (J-r) : Pol ι ℂ) ∈ traceSpace J := by
  apply Submodule.subset_span
  by_cases h : r≤J/2
  · exact ⟨⟨r,by omega⟩,rfl⟩
  · refine ⟨⟨J-r,by omega⟩,?_⟩
    unfold cyclicFrame
    dsimp only
    rw [show J-(J-r)=r by omega,two_flip]

end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.physical_trace_separation
#print axioms AdS5CFT4.Perturbative.BMN.cyclicFrame_independent
