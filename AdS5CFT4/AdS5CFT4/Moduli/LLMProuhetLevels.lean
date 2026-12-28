import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Prouhet
open Finset
open scoped BigOperators
def shiftLevels(S:Finset ℕ)(h:ℕ):Finset ℕ:=S.image (fun n=>n+h)
def splitLevels:ℕ→Finset ℕ×Finset ℕ
 | 0=>({0},∅)
 | m+1=>let q:=splitLevels m; (q.1∪shiftLevels q.2 (2^m),q.2∪shiftLevels q.1 (2^m))
def even(m:ℕ):Finset ℕ:=(splitLevels m).1
def odd(m:ℕ):Finset ℕ:=(splitLevels m).2
lemma even_succ(m:ℕ):even (m+1)=even m∪shiftLevels (odd m) (2^m):=rfl
lemma odd_succ(m:ℕ):odd (m+1)=odd m∪shiftLevels (even m) (2^m):=rfl
lemma level_bounds(m:ℕ):(∀n∈even m,n<2^m) ∧ (∀n∈odd m,n<2^m):=by
 induction m with
 | zero=>simp [even,odd,splitLevels]
 | succ m ih=>
   obtain ⟨E,O⟩:=ih
   constructor
   · intro n hn;rw [even_succ] at hn
     rcases mem_union.mp hn with h|h
     · have A:=E n h;rw [pow_succ];omega
     · obtain ⟨a,ha,rfl⟩:=mem_image.mp h
       have A:=O a ha;rw [pow_succ];omega
   · intro n hn;rw [odd_succ] at hn
     rcases mem_union.mp hn with h|h
     · have A:=O n h;rw [pow_succ];omega
     · obtain ⟨a,ha,rfl⟩:=mem_image.mp h
       have A:=E a ha;rw [pow_succ];omega
lemma low_high_disjoint(m:ℕ)(S T:Finset ℕ)(h:∀i∈S,i<2^m):Disjoint S (shiftLevels T (2^m)):=by
 apply Finset.disjoint_left.mpr
 intro i hi H
 obtain ⟨n,_,e⟩:=mem_image.mp H
 have A:=h i hi
 omega
lemma shift_card(S:Finset ℕ)(h:ℕ):(shiftLevels S h).card=S.card:=by
 unfold shiftLevels
 exact card_image_of_injective _ (fun _ _ e=>Nat.add_right_cancel e)
lemma card_sum(m:ℕ):(even m).card+(odd m).card=2^m:=by
 induction m with
 | zero=>simp [even,odd,splitLevels]
 | succ m ih=>
   rw [even_succ,odd_succ,card_union_of_disjoint (low_high_disjoint m _ _ (level_bounds m).1),
    card_union_of_disjoint (low_high_disjoint m _ _ (level_bounds m).2),shift_card,shift_card,pow_succ]
   omega
theorem card_each(m:ℕ):(even (m+1)).card=2^m ∧ (odd (m+1)).card=2^m:=by
 rw [even_succ,odd_succ,card_union_of_disjoint (low_high_disjoint m _ _ (level_bounds m).1),
  card_union_of_disjoint (low_high_disjoint m _ _ (level_bounds m).2),shift_card,shift_card]
 have H:=card_sum m
 constructor <;>omega

def powerDiff(m k:ℕ):ℝ:=(∑n∈even m,(n:ℝ)^k)-(∑n∈odd m,(n:ℝ)^k)
lemma shifted_power_sum(S:Finset ℕ)(h k:ℕ):
 (∑n∈shiftLevels S h,(n:ℝ)^k)=∑j∈range (k+1),((k.choose j:ℝ)*(h:ℝ)^(k-j))*(∑n∈S,(n:ℝ)^j):=by
 unfold shiftLevels
 rw [sum_image (fun a _ b _ e=>Nat.add_right_cancel e)]
 simp only [Nat.cast_add,add_pow]
 rw [sum_comm]
 apply sum_congr rfl;intro j _
 rw [mul_sum]
 apply sum_congr rfl;intro n _;ring
theorem power_recurrence(m k:ℕ):powerDiff (m+1) k= -∑j∈range k,((k.choose j:ℝ)*((2^m:ℕ):ℝ)^(k-j))*powerDiff m j:=by
 unfold powerDiff
 rw [even_succ,odd_succ,sum_union (low_high_disjoint m _ _ (level_bounds m).1),
  sum_union (low_high_disjoint m _ _ (level_bounds m).2),shifted_power_sum,shifted_power_sum,sum_range_succ,sum_range_succ]
 simp only [Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,one_mul]
 simp_rw [mul_sub,sum_sub_distrib]
 ring
theorem power_below_zero(m k:ℕ)(hk:k<m):powerDiff m k=0:=by
 induction m generalizing k with
 | zero=>omega
 | succ m ih=>
   rw [power_recurrence]
   have E:(∑j∈range k,((k.choose j:ℝ)*((2^m:ℕ):ℝ)^(k-j))*powerDiff m j)=0:=by
    apply sum_eq_zero;intro j hj
    rw [ih j (by have:=mem_range.mp hj;omega),mul_zero]
   rw [E,neg_zero]
theorem power_diag_ne(m:ℕ):powerDiff m m≠0:=by
 induction m with
 | zero=>norm_num [powerDiff,even,odd,splitLevels]
 | succ m ih=>
   rw [power_recurrence,sum_range_succ]
   have E:(∑j∈range m,(((m+1).choose j:ℝ)*((2^m:ℕ):ℝ)^(m+1-j))*powerDiff m j)=0:=by
    apply sum_eq_zero;intro j hj;rw [power_below_zero m j (mem_range.mp hj),mul_zero]
   rw [E,zero_add]
   apply neg_ne_zero.mpr
   apply mul_ne_zero _ ih
   have C:0<((m+1).choose m:ℕ):=Nat.choose_pos (by omega)
   have CR:0<((m+1).choose m:ℝ):=by exact_mod_cast C
   positivity
theorem different_sets(m:ℕ):even m≠odd m:=by
  intro e;apply power_diag_ne m;unfold powerDiff;rw [e,sub_self]
#print axioms card_each
#print axioms power_below_zero
#print axioms power_diag_ne
end AdS5CFT4.Moduli.LLM.Prouhet
