import Mathlib.Tactic.LinearCombination
import AdS5CFT4.SUSY.CoulombMHVChainRecursion
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
/-! Read the original vertex rule for a chain whose ordered
blocks give the numbers of assigned positive-helicity pairs.
The assignment multiplicity is the multinomial count q!/∏j q_j!
for distinct pairs. Actual same-chiral propagator normalization
2i was checked at six points. Here verify all cancellations of
factorials and i/2 powers for arbitrary path lengths. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombAll
open Finset
open scoped BigOperators
def pairVertex (f:ℕ→ℂ)(k:ℕ):ℂ:=2^(k+1)*(k.factorial:ℂ)*f k
def factProduct {q:ℕ}(b:Composition q):ℂ:=
  ∏j:Fin b.length,((b.blocksFun j).factorial:ℂ)
def assignmentCount {q:ℕ}(b:Composition q):ℂ:=(q.factorial:ℂ)/factProduct b
def pathTerm (f:ℕ→ℂ){q:ℕ}(b:Composition q):ℂ:=
  Complex.I^b.length*(2*Complex.I)^(b.length-1)*assignmentCount b*
    ∏j:Fin b.length,pairVertex f (b.blocksFun j)
def pathSum (f:ℕ→ℂ)(q:ℕ):ℂ:=∑s:Finset (Fin (q-1)),pathTerm f (fromCut q s)
def universalFactor (q:ℕ):ℂ:=Complex.I*2^(q+1)*(q.factorial:ℂ)

lemma fact_nonzero {q:ℕ}(b:Composition q):factProduct b≠0:=by
  unfold factProduct
  exact prod_ne_zero_iff.mpr (fun j _=>by exact_mod_cast (Nat.factorial_ne_zero (b.blocksFun j)))

lemma vert_product (f:ℕ→ℂ){q:ℕ}(b:Composition q):
    (∏j:Fin b.length,pairVertex f (b.blocksFun j))=
    2^(q+b.length)*factProduct b*(∏j:Fin b.length,f (b.blocksFun j)):=by
  unfold pairVertex factProduct
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,sum_add_distrib,b.sum_blocksFun]
  simp

lemma actual_i_power (q l:ℕ)(hl:0<l):
    Complex.I^l*(2*Complex.I)^(l-1)*2^(q+l)=
      Complex.I*2^(q+1)*(-4:ℂ)^(l-1):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  rw [Nat.succ_sub_one,show q+k.succ=q+1+k by omega,pow_succ,mul_pow,pow_add]
  calc
    _=Complex.I*2^(q+1)*(Complex.I^k*Complex.I^k)*(2^k*2^k):=by ring
    _=Complex.I*2^(q+1)*(Complex.I*Complex.I)^k*(2*2:ℂ)^k:=by
      rw [mul_pow,mul_pow]
    _=_:=by rw [Complex.I_mul_I,mul_assoc (Complex.I*2^(q+1)),←mul_pow];norm_num

theorem actual_path_normalization (f:ℕ→ℂ){q:ℕ}(H:0<q)(b:Composition q):
    pathTerm f b=universalFactor q*chainTerm f b:=by
  unfold pathTerm assignmentCount universalFactor chainTerm
  rw [vert_product]
  have A:=actual_i_power q b.length (b.length_pos_iff.mpr H)
  calc
    _=(Complex.I^b.length*(2*Complex.I)^(b.length-1)*2^(q+b.length))*
      (((q.factorial:ℂ)/factProduct b)*factProduct b)*(∏j:Fin b.length,f (b.blocksFun j)):=by ring
    _=_:=by rw [A,div_mul_cancel₀ _ (fact_nonzero b)];ring

theorem actual_total (f:ℕ→ℂ)(q:ℕ)(H:0<q):
    pathSum f q=universalFactor q*chainSum f q:=by
  unfold pathSum chainSum
  simp_rw [actual_path_normalization f H,mul_sum]

theorem effective_MHV_coefficients (f:ℕ→ℂ)
    (W:∀q:ℕ,1<q→pathSum f q=0)(q:ℕ)(H:0<q):
    f q=predicted (f 1) q:=by
  apply chain_recursion_unique f _ q H
  intro j J
  have E:=W j J
  rw [actual_total f j (by omega)] at E
  have D:universalFactor j≠0:=by
    unfold universalFactor
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (by norm_num)))
      (by exact_mod_cast Nat.factorial_ne_zero j)
  exact (mul_eq_zero.mp E).resolve_left D

#print axioms actual_path_normalization
#print axioms effective_MHV_coefficients
end AdS5CFT4.SUSY.Ward.CoulombAll
