import AdS5CFT4.Perturbative.TraceWord
/-! # Free matrix Wick sewing of an actual adjacent color face
Four color sums are kept before their Kronecker constraints. Reversing the
second pair of double lines closes one extra free color loop and gives
N Tr(AB). The other gluing gives two genuine traces, not a fictitious N.
Remainders A,B can be arbitrary multiletter words in any other matrices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6
open Matrix
open scoped BigOperators
variable {ι R:Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
def unit (a b:ι):Mat ι R:=Matrix.single a b 1
def atSite (A:Mat ι R) (a b c d:ι):=(A*(unit a b*unit c d)).trace
theorem atSite_value (A:Mat ι R) (a b c d:ι):atSite A a b c d=if b=c then A d a else 0:=by
  unfold atSite unit;by_cases h:b=c
  · subst c;rw [Matrix.single_mul_single_same,one_mul,Matrix.trace_mul_comm,unit_trace,one_mul,if_pos rfl]
  · rw [Matrix.single_mul_single_of_ne (1:R) a b c h 1,mul_zero,Matrix.trace_zero,if_neg h]
def sew (planar:Bool) (A B:Mat ι R):=
  ∑a:ι,∑b:ι,∑c:ι,∑d:ι,atSite A a b c d*
    (if planar then atSite B d c b a else atSite B b a d c)
theorem sew_planar (A B:Mat ι R):sew true A B=Fintype.card ι*(A*B).trace:=by
  simp only [sew,Bool.true_eq,ite_true,atSite_value]
  have row (a b c:ι):
      (∑d:ι,(if b=c then A d a else 0)*(if c=b then B a d else 0))=
      if c=b then ∑d:ι,A d a*B a d else 0:=by
    by_cases h:c=b
    · subst c;simp
    · simp [h,Ne.symm h]
  simp only [row,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Finset.mul_sum,trace,diag,Matrix.mul_apply]
  congr 1;rw [Finset.sum_comm]
theorem sew_crossed (A B:Mat ι R):sew false A B=A.trace*B.trace:=by
  simp only [sew,Bool.false_eq_true,ite_false,atSite_value,trace,diag]
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro a _;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro b _
  rw [Finset.sum_eq_single b (by intro i _ n;simp [Ne.symm n]) (by simp),
    Finset.sum_eq_single a (by intro i _ n;simp [Ne.symm n]) (by simp)];simp
end AdS5CFT4.Perturbative.SO6
#print axioms AdS5CFT4.Perturbative.SO6.sew_planar
#print axioms AdS5CFT4.Perturbative.SO6.sew_crossed
