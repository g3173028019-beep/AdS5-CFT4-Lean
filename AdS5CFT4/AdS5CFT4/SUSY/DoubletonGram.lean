import AdS5CFT4.SUSY.DoubletonPrimary
import Mathlib.Data.Nat.Choose.Vandermonde
/-! Actual positive tensor Bargmann weights, computed on the genuine
tensor basis; explicit primary norm via Vandermonde, not inferred
from the coefficient recurrence or an assigned inner product. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
def doubleWeight(p:DoubleOcc):ℝ:=gramWeight p.1*gramWeight p.2
def doubleGram(u v:DoubleFock):ℂ:=
 ∑p∈(doubleBasis.repr u).support,(doubleWeight p:ℂ)*star (doubleBasis.repr u p)*doubleBasis.repr v p
theorem doubleGram_self(u:DoubleFock):
 (doubleGram u u).re=∑p∈(doubleBasis.repr u).support,doubleWeight p*Complex.normSq (doubleBasis.repr u p):=by
 unfold doubleGram
 rw [Complex.re_sum]
 apply sum_congr rfl;intro p hp
 rw [mul_assoc,Complex.star_def,←Complex.normSq_eq_conj_mul_self]
 simp
theorem doubleGram_positive(u:DoubleFock)(hu:u≠0):0<(doubleGram u u).re:=by
 rw [doubleGram_self]
 have B:doubleBasis.repr u≠0:=by
  intro H;apply hu;apply doubleBasis.repr.injective;simpa using H
 obtain ⟨p,hp⟩:∃p,p∈(doubleBasis.repr u).support:=by
  exact Finset.nonempty_iff_ne_empty.mpr (by simpa [Finsupp.support_eq_empty] using B)
 have h0:doubleBasis.repr u p≠0:=Finsupp.mem_support_iff.mp hp
 have P(q:DoubleOcc):0<doubleWeight q:=mul_pos (weight_pos q.1) (weight_pos q.2)
 exact lt_of_lt_of_le
   (mul_pos (P p) (Complex.normSq_pos.mpr h0))
   (Finset.single_le_sum (f:=fun q=>doubleWeight q*Complex.normSq (doubleBasis.repr u q))
     (fun q _=>mul_nonneg (P q).le (Complex.normSq_nonneg _)) hp)
lemma degree_support(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ):
 (doubleBasis.repr (degreeVec s t l c)).support ⊆Finset.univ.image (degreeOcc s t l):=by
 intro p hp
 by_contra! H
 have E:∀k:Fin (l+1),degreeOcc s t l k≠p:=by
  intro k Q;apply H;exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Q⟩
 have Z:doubleCoord p (degreeVec s t l c)=0:=by
  unfold degreeVec
  simp_rw [map_sum,map_smul,←colPair_basis,doubleCoord_basis]
  apply sum_eq_zero;intro k hk
  rw [if_neg (show pairOcc s t k.val (l-k.val)≠p from E k)];simp
 exact (Finsupp.mem_support_iff.mp hp) Z
theorem degree_gram(s t:Finset (Fin 4))(l:ℕ)(c:Fin (l+1)→ℂ):
 (doubleGram (degreeVec s t l c) (degreeVec s t l c)).re=
 ∑k:Fin (l+1),doubleWeight (degreeOcc s t l k)*Complex.normSq (c k):=by
 rw [doubleGram_self]
 rw [sum_subset (degree_support s t l c)]
 · rw [sum_image (fun k _ k' _ h=>degreeOcc_inj s t l h)]
   apply sum_congr rfl;intro k hk
   change doubleWeight (degreeOcc s t l k)*
      Complex.normSq (doubleCoord (degreeOcc s t l k) (degreeVec s t l c))=_
   rw [degree_coord]
 · intro p hp hn
   have Z:doubleBasis.repr (degreeVec s t l c) p=0:=Finsupp.notMem_support_iff.mp hn
   simp [Z]
lemma degree_weight(s t:Finset (Fin 4))(l:ℕ)(k:Fin (l+1)):
 doubleWeight (degreeOcc s t l k)=(k.val.factorial:ℝ)^2*((l-k.val).factorial:ℝ)^2:=by
 simp [doubleWeight,degreeOcc,pairOcc,col_weight]
lemma signed_norm(k:ℕ):Complex.normSq ((-1:ℂ)^k)=1:=by
 induction k with
 | zero=>simp
 | succ k ih=>rw [pow_succ,Complex.normSq_mul,ih];norm_num
lemma primary_weighted_norm(s t:Finset (Fin 4))(l:ℕ)(k:Fin (l+1)):
 doubleWeight (degreeOcc s t l k)*Complex.normSq (primaryCoeff l k)=
 ((l.choose k.val:ℝ)^2)/(l.factorial:ℝ)^2:=by
 rw [degree_weight,primaryCoeff,Complex.normSq_div,signed_norm]
 simp only [pow_two,Complex.normSq_mul,Complex.normSq_natCast]
 have A:(k.val.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k.val
 have B:((l-k.val).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (l-k.val)
 have C:(l.choose k.val:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (show k.val≤l by have H:=k.isLt;omega)).ne'
 have H:(l.choose k.val:ℝ)*(k.val.factorial:ℝ)*((l-k.val).factorial:ℝ)=l.factorial:=by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k.val≤l by have H:=k.isLt;omega)
 rw [←H]
 field_simp [A,B,C] <;>ring
theorem primary_gram(s t:Finset (Fin 4))(l:ℕ):
 (doubleGram (doublePrimary s t l) (doublePrimary s t l)).re=
 ((2*l).choose l:ℝ)/(l.factorial:ℝ)^2:=by
 rw [doublePrimary,degree_gram]
 simp_rw [primary_weighted_norm,←Finset.sum_div]
 congr 1
 have H:(∑k:Fin (l+1),(l.choose k.val)^2)=(2*l).choose l:=by
  rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>(l.choose k)^2)]
  exact Nat.sum_range_choose_sq l
 exact_mod_cast H
#print axioms doubleGram_positive
#print axioms degree_gram
#print axioms primary_weighted_norm
#print axioms primary_gram
end AdS5CFT4.SUSY.Singleton
