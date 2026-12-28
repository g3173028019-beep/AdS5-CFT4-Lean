import AdS5CFT4.Protected.PlanarSingleCycle
import AdS5CFT4.Protected.SingleTraceGenerators
import AdS4CFT3.M2ActualProtectedDiagonalBlockProduct
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A real finite-color algebraic probe for the single-particle
degree J (J≤N). The actual matrix is diagonal with the J distinct
Jth roots of unity, padded by zero eigenvalues. Every lower positive
trace vanishes, whereas Tr Z^J=J. Thus the evaluation character
annihilates each true multiparticle product of total J. This
will supply a Riesz vector in the measured trace Hilbert sector,
not a formal planar Gram or a chosen pair of double traces. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr eval_tr literal_cycle)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace)
open AdS4CFT3.M2AllRankTraceGram (TraceType blockTrace)
open AdS4CFT3.M2ActualProtectedDiagonalBlockProduct (literal_block_product)
open scoped Classical ComplexConjugate

def root(J:ℕ):ℂ:=Complex.exp (2*Real.pi*Complex.I/J)
lemma root_primitive{J:ℕ}(hJ:0<J):IsPrimitiveRoot (root J) J:=
 Complex.isPrimitiveRoot_exp J hJ.ne'
def eigen(N J:ℕ)(i:Fin N):ℂ:=if i.val<J then root J^i.val else 0
def probeMatrix(N J:ℕ):Mat N:=Matrix.diagonal (eigen N J)
def value(N J:ℕ)(F:P N):ℂ:=eval (readMatrix (probeMatrix N J)) F

lemma eigen_powers{N J k:ℕ}(hN:J≤N)(hk:0<k):
 (∑i:Fin N,eigen N J i^k)=∑i∈range J,(root J^k)^i:=by
 unfold eigen
 rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>((if i<J then root J^i else 0:ℂ)^k))]
 have E(i:ℕ):((if i<J then root J^i else 0:ℂ)^k)=if i<J then (root J^k)^i else 0:=by
  split_ifs with hi
  · rw [←pow_mul,←pow_mul,mul_comm]
  · simp [zero_pow hk.ne']
 simp_rw [E]
 calc _=∑i∈range J,if i<J then (root J^k)^i else 0:=by
        symm;apply sum_subset (range_mono hN);intro i hi hn;simp [show ¬i<J by simpa only [mem_range] using hn]
      _=_:=by apply sum_congr rfl;intro i hi;simp [mem_range.mp hi]

lemma trace_eval{N J k:ℕ}(hN:J≤N)(hk:0<k):
 value N J (tr N k)=∑i∈range J,(root J^k)^i:=by
 unfold value probeMatrix
 rw [eval_tr,Matrix.diagonal_pow,Matrix.trace_diagonal]
 exact eigen_powers hN hk

theorem lower_trace_zero{N J k:ℕ}(hN:J≤N)(hk:0<k)(hkj:k<J):
 value N J (tr N k)=0:=by
 rw [trace_eval hN hk]
 have hJ:0<J:=lt_trans hk hkj
 have H:=root_primitive hJ
 have G:(root J^k)^J=1:=by rw [←pow_mul,mul_comm,pow_mul,H.pow_eq_one,one_pow]
 have R:root J^k≠1:=by
  intro E
  have H1: J∣k:=(H.pow_eq_one_iff_dvd _).mp E
  exact (not_le_of_gt hkj) (Nat.le_of_dvd hk H1)
 have Z:=geom_sum_mul (root J^k) J
 rw [G,sub_self] at Z
 exact (mul_eq_zero.mp Z).resolve_right (sub_ne_zero.mpr R)

theorem single_trace_read{N J:ℕ}(hN:J≤N)(hJ:0<J):
 value N J (tr N J)=(J:ℂ):=by
 rw [trace_eval hN hJ,(root_primitive hJ).pow_eq_one]
 simp

def word(N:ℕ)(ks:List ℕ):P N:=(ks.map (tr N)).prod
lemma word_cons(N k:ℕ)(ks:List ℕ):word N (k::ks)=tr N k*word N ks:=rfl
lemma value_word(N J:ℕ)(ks:List ℕ):
 value N J (word N ks)=(ks.map (fun k=>value N J (tr N k))).prod:=by
 unfold value word
 induction ks with
 | nil=>simp
 | cons k ks ih=>simp [ih]

lemma word_has_small(ks:List ℕ)(h:∀k∈ks,0<k)(hl:2≤ks.length):
 ∃k∈ks,0<k∧k<ks.sum:=by
 cases ks with
 | nil=>simp at hl
 | cons k ks=>
  have hk:=h k (by simp)
  have hs:0<ks.sum:=by
   cases ks with
   | nil=>simp at hl
   | cons l ls=>have hlt:=h l (by simp);simp;omega
  exact ⟨k,by simp,hk,by simp;omega⟩

lemma list_prod_zero_of_mem{xs:List ℂ}(h:(0:ℂ)∈xs):xs.prod=0:=by
 induction xs with
 | nil=>simp at h
 | cons x xs ih=>
  rcases List.mem_cons.mp h with h|h
  · simp [←h]
  · simp [ih h]

/-- Vanishing is on the actual matrix polynomial product, including
all multi-traces with arbitrarily many trace factors. -/
theorem all_multipart_trace_zero{N J:ℕ}(hN:J≤N)(ks:List ℕ)
 (hp:∀k∈ks,0<k)(hc:ks.sum=J)(hl:2≤ks.length):
 value N J (word N ks)=0:=by
 rw [value_word]
 obtain ⟨k,hk,hk0,hlt⟩:=word_has_small ks hp hl
 apply list_prod_zero_of_mem
 apply List.mem_map.mpr
 exact ⟨k,hk,lower_trace_zero hN hk0 (by simpa [hc] using hlt)⟩

/-- The full original trace word is precisely a literal permutation
observable, not merely a polynomial in chosen diagonal matrices. -/
def wordTrace:(ks:List ℕ)→TraceType ks.sum
 | []=>1
 | k::ks=>blockTrace (finRotate k) (wordTrace ks)

lemma actual_word_literal(N:ℕ)(ks:List ℕ)(hp:∀k∈ks,0<k):
 word N ks=literalTrace (wordTrace ks):=by
 induction ks with
 | nil=>
  change (1:P N)=literalTrace (1:TraceType 0)
  apply sub_eq_zero.mp
  apply AdS4CFT3.M2ActualProtectedTraceHermitianRestriction.hermitian_polynomial_separates
  intro A hA
  rw [map_sub,sub_eq_zero,map_one,AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.actual_trace_eval]
  simp [AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.contract,AdS4CFT3.M2AllRankTraceGram.Coloring]
 | cons k ks ih=>
  rw [word_cons,literal_cycle N k (hp k (by simp)),ih (fun j hj=>hp j (by simp [hj]))]
  exact (literal_block_product _ _).symm

#print axioms lower_trace_zero
#print axioms single_trace_read
#print axioms all_multipart_trace_zero
#print axioms actual_word_literal
end AdS5CFT4.Protected.SingleParticle
