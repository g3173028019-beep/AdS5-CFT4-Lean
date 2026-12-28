import AdS5CFT4.Protected.TauFieldCovariance
/-! Exact orientation-sensitive scalar and pseudoscalar Wick
spin contractions at arbitrary separated x-y. The transfer comes
from the original Maxwell field strength, with the complement
involution of increasing two-form slots. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open AdS5CFT4.Gauge AdS5CFT4.Gauge.FreeVector Finset Real
open scoped BigOperators
def spinMap(o:Bool)(i:Fslot):Fslot:=if o then complement i else i
def spinWeight(o:Bool)(i:Fslot):ℝ:=if o then dualSign i else 1
def spinGram(M:Fslot→Fslot→ℝ)(o p:Bool):ℝ:=
 ∑i:Fslot,∑j:Fslot,spinWeight o i*spinWeight p j*
  (M i j*M (spinMap o i) (spinMap p j)+M i (spinMap p j)*M (spinMap o i) j)
theorem tensor_column(r:Point)(hr:rSquare r≠0)(i j:Fslot):
 (∑k:Fslot,fieldTensor r k i*fieldTensor r k j)=if i=j then 1 else 0:=by
 have E(k:Fslot):fieldTensor r k i*fieldTensor r k j=fieldTensor r i k*fieldTensor r j k:=by rw [tensor_symmetric r k i,tensor_symmetric r k j]
 simp_rw [E,tensor_orthogonal r hr]
lemma even_even(r:Point)(hr:rSquare r≠0):spinGram (fieldTensor r) false false=12:=by
 unfold spinGram spinMap spinWeight
 simp only [Bool.false_eq_true,if_false,one_mul]
 have E(i:Fslot):(∑j:Fslot,(fieldTensor r i j*fieldTensor r i j+fieldTensor r i j*fieldTensor r i j))=2:=by
   rw [sum_add_distrib,tensor_orthogonal r hr];norm_num
 simp_rw [E]
 norm_num
lemma odd_even(r:Point)(hr:rSquare r≠0):spinGram (fieldTensor r) true false=0:=by
 unfold spinGram spinMap spinWeight
 simp only [Bool.false_eq_true,if_false,if_true,mul_one]
 have E(i:Fslot):(∑j:Fslot,dualSign i*(fieldTensor r i j*fieldTensor r (complement i) j+fieldTensor r i j*fieldTensor r (complement i) j))=0:=by
   rw [←mul_sum,sum_add_distrib,tensor_orthogonal r hr];simp [show ¬i=complement i from fun h=>complement_distinct i h.symm]
 simp_rw [E];simp
lemma even_odd(r:Point)(hr:rSquare r≠0):spinGram (fieldTensor r) false true=0:=by
 unfold spinGram spinMap spinWeight
 simp only [Bool.false_eq_true,if_false,if_true,one_mul]
 rw [sum_comm]
 have E(j:Fslot):(∑i:Fslot,dualSign j*(fieldTensor r i j*fieldTensor r i (complement j)+fieldTensor r i (complement j)*fieldTensor r i j))=0:=by
   rw [←mul_sum]
   have A:(∑i:Fslot,fieldTensor r i (complement j)*fieldTensor r i j)=0:=by rw [tensor_column r hr];simp [complement_distinct j]
   have B:(∑i:Fslot,fieldTensor r i j*fieldTensor r i (complement j))=0:=by rw [tensor_column r hr];simp [show ¬j=complement j from fun h=>complement_distinct j h.symm]
   rw [sum_add_distrib,A,B];ring
 simp_rw [E];simp
lemma dual_first(r:Point)(hr:rSquare r≠0)(i j:Fslot):
 dualSign i*dualSign j*(fieldTensor r i j*fieldTensor r (complement i) (complement j))=
 -(fieldTensor r i j)^2:=by
 have H:=tensor_dual_odd r hr i (complement j)
 rw [dual_invariant,complement_twice] at H
 have E:=dual_square j
 linear_combination dualSign j*fieldTensor r i j*H-fieldTensor r i j^2*E
lemma dual_second(r:Point)(hr:rSquare r≠0)(i j:Fslot):
 dualSign i*dualSign j*(fieldTensor r i (complement j)*fieldTensor r (complement i) j)=
 -(fieldTensor r i (complement j))^2:=by
 have H:=tensor_dual_odd r hr i j
 have E:=dual_square j
 linear_combination dualSign j*fieldTensor r i (complement j)*H-fieldTensor r i (complement j)^2*E
lemma sum_complement(f:Fslot→ℝ):(∑i:Fslot,f (complement i))=∑i:Fslot,f i:=by
 norm_num [Fin.sum_univ_succ,complement] <;>ring
lemma odd_odd(r:Point)(hr:rSquare r≠0):spinGram (fieldTensor r) true true= -12:=by
 unfold spinGram spinMap spinWeight
 simp only [if_true,mul_add]
 simp_rw [dual_first r hr,dual_second r hr]
 have E(i:Fslot):(∑j:Fslot,(-(fieldTensor r i j)^2+ -(fieldTensor r i (complement j))^2))= -2:=by
   rw [sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_neg_distrib]
   rw [show (∑j:Fslot,fieldTensor r i (complement j)^2)=∑j:Fslot,fieldTensor r i j^2 from sum_complement (fun j=>fieldTensor r i j^2)]
   simp_rw [pow_two,tensor_orthogonal r hr,if_true]
   norm_num
 simp_rw [E]
 norm_num
theorem all_spin(r:Point)(hr:rSquare r≠0):
 spinGram (fieldTensor r) false false=12 ∧ spinGram (fieldTensor r) true true= -12 ∧
 spinGram (fieldTensor r) true false=0 ∧ spinGram (fieldTensor r) false true=0:=
 ⟨even_even r hr,odd_odd r hr,odd_even r hr,even_odd r hr⟩
lemma spin_scale(M:Fslot→Fslot→ℝ)(s:ℝ)(o p:Bool):
 spinGram (fun i j=>s*M i j) o p=s^2*spinGram M o p:=by
 unfold spinGram
 simp only [mul_sum]
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj;ring
theorem physical_spin(y:ℝ)(r:Point)(hr:rSquare r≠0):
 spinGram (physicalF y r) false false=12*(Fscale y r)^2 ∧
 spinGram (physicalF y r) true true= -12*(Fscale y r)^2 ∧
 spinGram (physicalF y r) true false=0 ∧ spinGram (physicalF y r) false true=0:=by
 have E:physicalF y r=fun i j=>Fscale y r*fieldTensor r i j:=by funext i j;exact measured_F_read y r hr i j
 rw [E];simp_rw [spin_scale,even_even r hr,odd_odd r hr,odd_even r hr,even_odd r hr]
 constructor
 · ring
 · constructor
   · ring
   · simp
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.all_spin
#print axioms AdS5CFT4.Protected.Tau.physical_spin
