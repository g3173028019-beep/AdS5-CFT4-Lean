import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
/-! Exact finite weight decomposition underlying the S³ cylinder
Gegenbauer expansion. The symmetric Laurent coefficient of the
complex-conjugate binomial pair is resolved into complete strings
of weights l,l−2,...,−l. A difference of adjacent coefficients is
the multiplicity of each angular string (not an assumed partial wave). -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Finset
open scoped BigOperators
variable {R:Type*}[CommRing R]

def angularWord(m:ℕ)(z w:R):R:=∑j∈range (m+1),z^(m-j)*w^j

def adjacent(c:ℕ→R):ℕ→R
 | 0=>c 0
 | k+1=>c (k+1)-c k

theorem telescope(c:ℕ→R)(k:ℕ):∑j∈range (k+1),adjacent c j=c k:=by
 induction k with
 | zero=>simp [adjacent]
 | succ k ih=>rw [sum_range_succ,ih,adjacent];ring

def layer(m n:ℕ)(z w:R):R:=
 ∑j∈range (m+1),if n≤j ∧ n≤m-j then z^(m-j)*w^j else 0

lemma weighted_layer(m j:ℕ)(hj:j≤m)(d:ℕ→R):
 (∑n∈range (m+1),if n≤j∧n≤m-j then d n else 0)=
 ∑n∈range (min j (m-j)+1),d n:=by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_range]
 omega

/-- Full symmetric finite polynomial, reconstructed from the exact
angular layer multiplicities by exchanging two finite sums. -/
theorem finite_symmetric_layers(c:ℕ→R)(m:ℕ)(z w:R)(hs:∀j≤m,c j=c (m-j)):
 (∑n∈range (m+1),adjacent c n*layer m n z w)=
 ∑j∈range (m+1),c j*(z^(m-j)*w^j):=by
 unfold layer
 simp_rw [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro j hj
 have H:j≤m:=by simpa using hj
 simp_rw [mul_ite,mul_zero]
 rw [show (∑n∈range (m+1),if n≤j∧n≤m-j then adjacent c n*(z^(m-j)*w^j) else 0)=
   (∑n∈range (m+1),if n≤j∧n≤m-j then adjacent c n else 0)*(z^(m-j)*w^j) by
      rw [sum_mul];apply sum_congr rfl;intro n _;rw [ite_mul,zero_mul],
   weighted_layer m j H,telescope]
 congr 1
 by_cases hj':j≤m-j
 · rw [min_eq_left hj']
 · rw [min_eq_right (by omega),←hs j H]

lemma layer_empty(m n:ℕ)(h:m<2*n)(z w:R):layer m n z w=0:=by
 unfold layer
 apply sum_eq_zero
 intro j hj
 rw [if_neg (by
   have E:j≤m:=by simpa using hj
   omega)]

/-- Each surviving layer has a literal complete l+1-term angular
word, where l=m−2n, with the removed equal powers (zw)^n. -/
theorem layer_word(m n:ℕ)(h:2*n≤m)(z w:R):
 layer m n z w=(z*w)^n*angularWord (m-2*n) z w:=by
 unfold layer angularWord
 rw [←sum_filter,mul_sum]
 symm
 refine sum_bij (fun j _=>j+n) ?_ ?_ ?_ ?_
 · intro j hj
   simp only [mem_range] at hj
   simp only [mem_filter,mem_range]
   omega
 · intro a _ b _ E;omega
 · intro j hj
   simp only [mem_filter,mem_range] at hj
   refine ⟨j-n,?_,by omega⟩
   simpa only [mem_range] using (show j-n<m-2*n+1 by omega)
 · intro j hj
   simp only [mem_range] at hj
   rw [mul_pow,show m-(j+n)=n+(m-2*n-j) by omega,pow_add,pow_add]
   ring

theorem finite_angular_expansion(c:ℕ→R)(m:ℕ)(z w:R)(hs:∀j≤m,c j=c (m-j)):
 (∑n∈range (m/2+1),adjacent c n*(z*w)^n*angularWord (m-2*n) z w)=
 ∑j∈range (m+1),c j*(z^(m-j)*w^j):=by
 rw [←finite_symmetric_layers c m z w hs]
 have H:(∑n∈range (m/2+1),adjacent c n*layer m n z w)=
     ∑n∈range (m+1),adjacent c n*layer m n z w:=by
   apply sum_subset
   · intro n hn
     simp only [mem_range] at *
     omega
   · intro n hn hno
     rw [layer_empty m n (by simp only [mem_range] at hno;omega),mul_zero]
 rw [←H]
 apply sum_congr rfl
 intro n hn
 rw [layer_word m n (by simp only [mem_range] at hn;omega)]
 ring

#print axioms finite_symmetric_layers
#print axioms layer_word
#print axioms finite_angular_expansion
end AdS5CFT4.Protected.GlobalCylinder
