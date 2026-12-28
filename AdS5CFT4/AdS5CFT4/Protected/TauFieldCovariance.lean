import AdS5CFT4.Protected.TwoFormFreeFieldStrength
/-! Actual free Maxwell marginal field-strength covariance at
arbitrary separated four-vectors, including parity of the Hodge
dual. Six increasing slots encode (01,02,03,23,13,12), so orientation
and the sign of the (02,13) pair are explicit. The covariance is
independently differentiated in TwoFormFree, not a conformal guess. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open AdS5CFT4.Gauge AdS5CFT4.Gauge.FreeVector
open AdS5CFT4.Protected.TwoFormFree
open Finset Real
open scoped BigOperators
abbrev Fslot:=Fin 6
def leftIndex:Fslot→Space:=![0,0,0,2,1,1]
def rightIndex:Fslot→Space:=![1,2,3,3,3,2]
def complement:Fslot→Fslot:=![3,4,5,0,1,2]
def dualSign(i:Fslot):ℝ:=if i=1∨i=4 then -1 else 1
lemma complement_twice(i:Fslot):complement (complement i)=i:=by fin_cases i <;>rfl
lemma dual_invariant(i:Fslot):dualSign (complement i)=dualSign i:=by fin_cases i <;>norm_num [dualSign,complement]
lemma complement_distinct(i:Fslot):complement i≠i:=by fin_cases i <;>decide
lemma dual_square(i:Fslot):dualSign i^2=1:=by unfold dualSign;split_ifs <;>norm_num
def reflectWedge(u v:Space→ℝ)(i:Fslot):ℝ:=u (leftIndex i)*v (rightIndex i)-u (rightIndex i)*v (leftIndex i)
def fieldTensor(r:Point)(i j:Fslot):ℝ:=
 antisym4 r (leftIndex i) (rightIndex i) (leftIndex j) (rightIndex j)
lemma wedge_read(r:Point)(i j:Fslot):
 fieldTensor r i j=reflectWedge (invert4 r (leftIndex i)) (invert4 r (rightIndex i)) j:=rfl
lemma reflect_pair(r:Point)(hr:rSquare r≠0)(a b:Space):
 (∑c:Space,invert4 r a c*invert4 r b c)=delta a b:=by
 fin_cases a <;>fin_cases b <;>
 norm_num [invert4,delta,Fin.sum_univ_four] <;>field_simp [hr] <;>
 simp only [rSquare,Fin.sum_univ_four] <;>ring
lemma wedge_gram(u v w t:Space→ℝ):
 (∑i:Fslot,reflectWedge u v i*reflectWedge w t i)=
 (∑a:Space,u a*w a)*(∑a:Space,v a*t a)-(∑a:Space,u a*t a)*(∑a:Space,v a*w a):=by
 norm_num [reflectWedge,leftIndex,rightIndex,Fin.sum_univ_four,Fin.sum_univ_succ] <;>ring
theorem tensor_orthogonal(r:Point)(hr:rSquare r≠0)(i j:Fslot):
 (∑k:Fslot,fieldTensor r i k*fieldTensor r j k)=if i=j then 1 else 0:=by
 simp_rw [wedge_read]
 rw [wedge_gram,reflect_pair r hr,reflect_pair r hr,reflect_pair r hr,reflect_pair r hr]
 fin_cases i <;>fin_cases j <;>norm_num [leftIndex,rightIndex,delta]
theorem tensor_symmetric(r:Point)(i j:Fslot):fieldTensor r i j=fieldTensor r j i:=by
 unfold fieldTensor antisym4 invert4 delta
 have H(a b:Space):(if a=b then (1:ℝ) else 0)=(if b=a then 1 else 0):=by
   by_cases E:a=b
   · simp [E]
   · simp [E,Ne.symm E]
 rw [H (leftIndex i) (leftIndex j),H (rightIndex i) (rightIndex j),
    H (leftIndex i) (rightIndex j),H (rightIndex i) (leftIndex j)]
 ring
/- Inversion reverses the boundary orientation, hence anticommutes
with the four-dimensional Euclidean Hodge star on two-forms. -/
set_option maxHeartbeats 1200000 in
theorem tensor_dual_odd(r:Point)(hr:rSquare r≠0)(i j:Fslot):
 dualSign i*fieldTensor r (complement i) j=
 -(dualSign j*fieldTensor r i (complement j)):=by
 fin_cases i <;>fin_cases j <;>
   norm_num [dualSign,fieldTensor,antisym4,invert4,delta,leftIndex,rightIndex,complement] <;>
   field_simp [hr] <;>simp only [rSquare,Fin.sum_univ_four] <;>ring
def coupling(y:ℝ):ℝ:=1/(π*y)
def Fscale(y:ℝ)(r:Point):ℝ:=4*coupling y/(rSquare r)^2
def physicalF(y:ℝ)(r:Point)(i j:Fslot):ℝ:=
 fullFF (coupling y) r (leftIndex i) (rightIndex i) (leftIndex j) (rightIndex j)
theorem measured_F_read(y:ℝ)(r:Point)(hr:rSquare r≠0)(i j:Fslot):
 physicalF y r i j=Fscale y r*fieldTensor r i j:=by
 unfold physicalF
 rw [actual_FF _ _ hr]
 rfl
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.tensor_orthogonal
#print axioms AdS5CFT4.Protected.Tau.tensor_dual_odd
#print axioms AdS5CFT4.Protected.Tau.measured_F_read
