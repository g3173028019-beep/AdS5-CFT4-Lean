import AdS5CFT4.Protected.RoundFiveCartesian
/-! Recovery split: isolate shared Cartesian polarization helpers from
the incomplete scalar projection proof, allowing the recovered vector
leaf to be independently checked without claiming the missing scalar leaf. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange
open RoundFive
lemma scalar_symm(a b:Six):scalar a b=scalar b a:=by simp [scalar,mul_comm]
def ep:Six:=![1,Complex.I,0,0,0,0]
def em:Six:=![1/2,-Complex.I/2,0,0,0,0]
lemma tests:scalar ep ep=0 ∧ scalar em em=0 ∧ scalar ep em=1 ∧ scalar em ep=1:=by
 unfold scalar ep em;simp [Fin.sum_univ_succ,Complex.I_sq];ring_nf <;>norm_num [Complex.I_sq]
end AdS5CFT4.Protected.MixedExchange
#print axioms AdS5CFT4.Protected.MixedExchange.tests
