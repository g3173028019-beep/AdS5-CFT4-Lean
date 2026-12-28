import AdS5CFT4.Protected.TracelessGenerators
import AdS4CFT3.M2ActualProtectedDiagonalPowerTraces
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! # Which SYM single traces are genuinely new at finite N?
A rank-N traceless matrix does not supply a new generator for every supergravity KK
harmonic. For 2≤J≤N we construct a one-parameter probe of the *measured traceless*
symmetric quotient with all lower positive single traces zero and
Tr(Z^J)=(-1)^(J+1) J t. Thus Tr(Z^J) is not even a function of the lower traces.
Above N the same Newton identity instead gives a recurrence with no new e_J term.
The probe is a character of the symmetric algebra (no assumption of diagonalizability
of every matrix). This is a holomorphic free protected-algebra statement, not an
isometry of interacting Hilbert spaces. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleTrace
open Traceless MvPolynomial Finset
open scoped Classical

def power (N k : ℕ) : SymPoly N := ⟨psum (Fin N) ℂ k,psum_isSymmetric _ _ _⟩

theorem actual_cycle (N d : ℕ) :
    AdS4CFT3.M2ActualProtectedDiagonalTraceSpace.diagTrace (N:=N) (finRotate (d+1)) =
      (power N (d+1) : MvPolynomial (Fin N) ℂ) :=
  AdS4CFT3.M2ActualProtectedDiagonalPowerTraces.actual_single_cycle_powerSum d

theorem actual_matrix (N k : ℕ) (v : Fin N → ℂ) :
    Matrix.trace ((Matrix.diagonal v)^k) = eval v (power N k).val := by
  simp [power,psum,Matrix.diagonal_pow,Matrix.trace]

theorem scalar_charge (N k : ℕ) (a : ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace ((a • Z)^k) = a^k * Matrix.trace (Z^k) := by
  rw [smul_pow,Matrix.trace_smul,smul_eq_mul]

theorem newton (N k : ℕ) (h : 0<k) :
    power N k = (-1)^(k+1) * k * elementary N k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1)^a.1 * elementary N a.1 * power N a.2 := by
  apply Subtype.ext
  simpa [elementary,power] using psum_eq_mul_esymm_sub_sum (Fin N) ℂ k h

/-- A line in the coefficient space of the characteristic polynomial with e₁=0,
the jth surviving coordinate equal to z, and all other surviving coordinates zero. -/
def probe {r : ℕ} (j : Fin r) (z : ℂ) : SymPoly (r+1) →+* ℂ :=
  (eval (fun i => if i=j then z else 0)).comp (dropCenter r)

theorem probe_elementary {r : ℕ} (j : Fin r) (z : ℂ) (d : ℕ) (hd : 0<d)
    (hd' : d ≤ j.val+2) :
    probe j z (elementary (r+1) d) = if d=j.val+2 then z else 0 := by
  match d with
  | 0 => omega
  | 1 => simp [probe,dropCenter_zero]
  | d+2 =>
    have hd'' : d<r := by omega
    let i : Fin r := ⟨d,hd''⟩
    change eval _ (dropCenter r (elementary (r+1) (i.val+2))) = _
    rw [dropCenter_succ,eval_X]
    simp [i,Fin.ext_iff]

theorem probe_power {r : ℕ} (j : Fin r) (z : ℂ) (d : ℕ) (h : 0<d) (hd : d≤j.val+2) :
    probe j z (power (r+1) d) = if d=j.val+2 then (-1:ℂ)^(d+1)*d*z else 0 := by
  rw [newton _ _ h,map_sub,map_sum]
  have ht : (∑ a ∈ antidiagonal d with a.1 ∈ Set.Ioo 0 d,
      probe j z ((-1)^a.1 * elementary (r+1) a.1 * power (r+1) a.2))=0 := by
    apply sum_eq_zero
    intro a ha
    have hI := (mem_filter.mp ha).2
    have hpos : 0 < a.1 := hI.1
    have hlt : a.1 < d := hI.2
    simp [probe_elementary j z a.1 hpos (by omega),show a.1 ≠ j.val+2 by omega]
  rw [ht,sub_zero,map_mul,map_mul,map_pow,map_neg,map_one,map_natCast,probe_elementary j z d h hd]
  split <;> simp_all

/-- On the *same* pair of traceless quotient evaluations every lower positive
power trace agrees and the degree-J single trace differs. -/
theorem primitive_at_finite_rank {r : ℕ} (j : Fin r) :
    (∀ m, 0<m → m<j.val+2 → probe j 0 (power (r+1) m) = probe j 1 (power (r+1) m)) ∧
    probe j 0 (power (r+1) (j.val+2)) ≠ probe j 1 (power (r+1) (j.val+2)) := by
  constructor
  · intro m hm hm'
    simp [probe_power j _ m hm hm'.le, ne_of_lt hm']
  · have hn : (j.val:ℂ)+2 ≠ 0 := by exact_mod_cast (show j.val+2≠0 by omega)
    simp [probe_power j _ _ (show 0<j.val+2 by omega) (le_refl _),hn]

theorem above_cutoff (N k : ℕ) (hk : N<k) :
    power N k = -∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
      (-1)^a.1 * elementary N a.1 * power N a.2 := by
  rw [newton N k (by omega)]
  have he : elementary N k=0 := by
    apply Subtype.ext
    change esymm (Fin N) ℂ k=0
    have hcard : (univ : Finset (Fin N)).card < k := by simpa using hk
    rw [esymm,Finset.powersetCard_eq_empty.mpr hcard]
    simp
  rw [he,mul_zero,zero_sub]

end AdS5CFT4.Protected.SingleTrace
#print axioms AdS5CFT4.Protected.SingleTrace.actual_matrix
#print axioms AdS5CFT4.Protected.SingleTrace.primitive_at_finite_rank
#print axioms AdS5CFT4.Protected.SingleTrace.above_cutoff
