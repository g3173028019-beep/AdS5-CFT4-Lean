import AdS5CFT4.Protected.NormalLinearIsometry
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Common arbitrary-dimensional measured linear Gaussian powers.
Extracted as a dimension-independent creation/annihilation
recurrence: neither the previous S⁵ angular density nor an ABJM
weight is imported. This will be specialized to two actual
complex planes (four real boundary coordinates) for HKLL. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open AdS5CFT4.Protected.WickReal.Frame
open AdS5CFT4.Protected.Gaussian (inner inner_coeff)
open AdS5CFT4.Perturbative.BargmannTransport MvPolynomial Finset
open scoped BigOperators ComplexConjugate Classical
variable {ι:Type*}[Fintype ι]
lemma annihilation_power(a b:ι→ℂ)(n:ℕ):
    annihilation a (creation b^(n+1))=C ((n+1:ℂ)*pairing a b)*creation b^n:=by
  induction n with
  |zero=>simpa using lower_creation a b
  |succ n ih=>
    rw [pow_succ,annihilation_mul,ih,lower_creation]
    simp only [pow_succ,map_mul,map_add,map_ofNat,map_natCast,map_one,Nat.cast_succ]
    ring
lemma const_creation(a:ι→ℂ):constantCoeff (creation a)=0:=by simp [creation,map_sum]
lemma vacuum_creation(a:ι→ℂ)(n:ℕ):
    inner 1 (creation a^n)=if n=0 then 1 else 0:=by
  rw [show (1:P ι)=C 1 from (map_one C).symm,constant_vac,map_pow,const_creation]
  by_cases H:n=0 <;>simp [H]
theorem measured_linear_powers(a b:ι→ℂ)(m n:ℕ):
    inner (creation a^m) (creation b^n)=if m=n then (m.factorial:ℂ)*pairing a b^m else 0:=by
  induction m generalizing n with
  |zero=>simpa [eq_comm] using vacuum_creation b n
  |succ m ih=>
    rw [pow_succ',measured_ca]
    cases n with
    |zero=>simp [annihilation,inner_coeff]
    |succ n=>
      rw [annihilation_power,inner_scalarR,ih]
      by_cases H:m=n
      · subst n
        simp [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ] <;>ring
      · simp [H]
#print axioms annihilation_power
#print axioms measured_linear_powers
end AdS5CFT4.Protected.HKLL
