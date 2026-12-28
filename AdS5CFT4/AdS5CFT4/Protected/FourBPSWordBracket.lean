import AdS5CFT4.Protected.FourBPSWordWeights
/-! Lifting actual singleton brackets to arbitrary finite
words. Even/odd same-site terms are the actual local
commutator; different sites commute. Odd/odd distinct
terms cancel by the verified graded parity prefix. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset Matrix

def prefixBase{n:ℕ}(j:Fin n)(i:Fin n):Op:=if i<j then parityOp else 1
lemma prefix_as_update{n:ℕ}(j:Fin n)(A:Op):
 prefixFamily j A=Function.update (prefixBase j) j A:=by
 funext i
 by_cases h:i=j
 · subst i;simp [prefixFamily]
 · simp [prefixFamily,prefixBase,h]
lemma odd_site_add{n:ℕ}(j:Fin n)(A B:Op):oddSite j (A+B)=oddSite j A+oddSite j B:=by
 unfold oddSite
 simp_rw [prefix_as_update]
 exact PiTensorProduct.map_update_add (prefixBase j) j A B
lemma odd_site_zero{n:ℕ}(j:Fin n):oddSite j 0=0:=by
 have E:=odd_site_add j (0:Op) 0
 simp only [add_zero] at E
 exact add_left_cancel (show oddSite j (0:Op)+oddSite j (0:Op)=oddSite j (0:Op)+0 by rw [add_zero];exact E.symm)
lemma odd_site_sub{n:ℕ}(j:Fin n)(A B:Op):oddSite j (A-B)=oddSite j A-oddSite j B:=by
 apply eq_sub_iff_add_eq.mpr
 rw [←odd_site_add,show A-B+B=A by abel]
lemma word_odd_sub(n:ℕ)(A B:Op):wordOdd n (A-B)=wordOdd n A-wordOdd n B:=by
 unfold wordOdd;simp_rw [odd_site_sub,sum_sub_distrib]

theorem even_odd_same_left{n:ℕ}(j:Fin n)(A B:Op):site j A*oddSite j B=oddSite j (A*B):=by
 unfold site oddSite
 rw [←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map
 funext i
 by_cases h:i=j
 · subst i;simp [siteFamily_here,oddFamily_here]
 · simp [siteFamily_else i j A h,Pi.mul_apply,prefixFamily,h]
theorem even_odd_same_right{n:ℕ}(j:Fin n)(A B:Op):oddSite j B*site j A=oddSite j (B*A):=by
 unfold site oddSite
 rw [←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map
 funext i
 by_cases h:i=j
 · subst i;simp [siteFamily_here,oddFamily_here]
 · simp [siteFamily_else i j A h,Pi.mul_apply,prefixFamily,h]

theorem even_odd_other{n:ℕ}(j i:Fin n)(ne:j≠i)(A B:Op)
 (hP:A*parityOp=parityOp*A):site j A*oddSite i B=oddSite i B*site j A:=by
 unfold site oddSite
 rw [←PiTensorProduct.map_mul,←PiTensorProduct.map_mul]
 apply congrArg PiTensorProduct.map
 funext k
 by_cases h:k=j
 · subst k
   rcases lt_or_gt_of_ne ne with H|H
   · simpa [siteFamily_here,oddFamily_before j i B H] using hP
   · simp [siteFamily_here,oddFamily_after j i B H]
 · simp [siteFamily_else k j A h,Pi.mul_apply]

theorem word_even_odd_bracket(n:ℕ)(A B:Op)(hP:A*parityOp=parityOp*A):
 wordEven n A*wordOdd n B-wordOdd n B*wordEven n A=wordOdd n (A*B-B*A):=by
 unfold wordEven wordOdd
 rw [sum_mul,sum_mul]
 simp_rw [mul_sum]
 rw [show (∑i:Fin n,∑j:Fin n,oddSite i B*site j A)=∑j:Fin n,∑i:Fin n,oddSite i B*site j A from sum_comm]
 rw [←sum_sub_distrib]
 simp_rw [←sum_sub_distrib]
 have E(j i:Fin n):site j A*oddSite i B-oddSite i B*site j A=
  if j=i then oddSite j (A*B-B*A) else 0:=by
   by_cases h:j=i
   · subst i;rw [even_odd_same_left,even_odd_same_right,←odd_site_sub,if_pos rfl]
   · rw [even_odd_other j i h A B hP,sub_self,if_neg h]
 simp_rw [E]
 simp

theorem word_odd_anti(n:ℕ)(A B:Op)(hA:parityOp*A= -(A*parityOp))(hB:parityOp*B= -(B*parityOp)):
 wordOdd n A*wordOdd n B+wordOdd n B*wordOdd n A=wordEven n (A*B+B*A):=by
 unfold wordOdd wordEven
 rw [sum_mul,sum_mul]
 simp_rw [mul_sum]
 rw [show (∑i:Fin n,∑j:Fin n,oddSite i B*oddSite j A)=∑j:Fin n,∑i:Fin n,oddSite i B*oddSite j A from sum_comm,←sum_add_distrib]
 simp_rw [←sum_add_distrib]
 have E(j i:Fin n):oddSite j A*oddSite i B+oddSite i B*oddSite j A=
  if j=i then site j (A*B+B*A) else 0:=by
   by_cases h:j=i
   · subst i;rw [actual_same_slot,actual_same_slot,←site_add,if_pos rfl]
   · rw [actual_distinct_slot j i h A B hA hB,neg_add_cancel,if_neg h]
 simp_rw [E]
 simp

#print axioms word_even_odd_bracket
#print axioms word_odd_anti
end AdS5CFT4.Protected.FourBPS
