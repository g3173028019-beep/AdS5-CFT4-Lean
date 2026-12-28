import AdS5CFT4.Localization.SymmetricOccupationFactorial
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
/-! Exact finite-rank shifted complete homogeneous character for every
commutative scalar ring. All multivariate binomial coefficients are
derived from the original occupation alphabet, not fit to derivatives. -/
noncomputable section
open Finset
namespace AdS5CFT4.Localization.SymmetricOccupationFactorial
variable {α:Type*}[Fintype α][DecidableEq α]
variable {R:Type*}[CommSemiring R]

theorem pad_binomial {n k:ℕ}(H:n≤k)(x:R):
    (1+x)^n=∑r:Fin (k+1),(n.choose r.val:R)*x^r.val:=by
  rw [add_comm,add_pow,Fin.sum_univ_eq_sum_range (fun r:ℕ↦(n.choose r:R)*x^r)]
  simp only [one_pow,mul_one]
  simp_rw [mul_comm (x^_) (_:R)]
  have E:range (n+1)⊆range (k+1):=range_mono (by omega)
  apply sum_subset E
  intro i _ J
  have I:n<i:=by simpa [mem_range] using J
  rw [Nat.choose_eq_zero_of_lt I,Nat.cast_zero,zero_mul]
theorem marked_product (k:ℕ)(p:Sym α k)(x:α→R):
    (∏i,(1+x i)^(p.val.count i))=
      ∑r:α→Fin (k+1),(∏i,(p.val.count i).choose (r i).val:R)*(∏i,x i^(r i).val):=by
  have B:∀i:α,p.val.count i≤k:=fun i↦(Multiset.count_le_card i p.val).trans_eq p.prop
  simp_rw [pad_binomial (B _)]
  rw [Fintype.prod_sum]
  apply sum_congr rfl;intro r _
  simp [prod_mul_distrib,Nat.cast_prod]

def coefficient(k:ℕ)(r:α→ℕ):ℕ:=
  if markedTotal r≤k then (Fintype.card α+k-1).choose (k-markedTotal r) else 0

theorem complete_shift (k:ℕ)(x:α→R):
    (∑p:Sym α k,∏i,(1+x i)^(p.val.count i))=
      ∑r:α→Fin (k+1),(coefficient k (fun i↦(r i).val):R)*(∏i,x i^(r i).val):=by
  simp_rw [marked_product k _ x]
  rw [sum_comm]
  apply sum_congr rfl;intro r _
  rw [←sum_mul]
  simp_rw [←Nat.cast_prod]
  rw [←Nat.cast_sum]
  have E:=occupation_moments (fun i↦(r i).val) k
  rw [show (∑p:Sym α k,∏i,(p.val.count i).choose (r i).val)=coefficient k (fun i↦(r i).val) from E]
#print axioms complete_shift
end AdS5CFT4.Localization.SymmetricOccupationFactorial
