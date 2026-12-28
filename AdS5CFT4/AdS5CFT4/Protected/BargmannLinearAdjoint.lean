import AdS5CFT4.Protected.NormalLinearIsometry

/-! The actual full complex Gaussian lift of an arbitrary linear map,
not necessarily unitary or square, has the lift of its conjugate
transpose as measured polynomial adjoint. This supplies the genuine
flavor-sum/erase map and orthogonal traceless projection with the same
original Wick measure; no formal second-quantization rule assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.Frame
open MvPolynomial Finset
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate Classical
variable {ι κ:Type*}[Fintype ι][Fintype κ]

def adjointRows(A:ι→κ→ℂ):κ→ι→ℂ:=fun j i=>conj (A i j)
lemma lift_X (A:ι→κ→ℂ)(i:ι):lift A (X i)=creation (A i):=aeval_X _ _
lemma derivative_adjoint_rows(A:ι→κ→ℂ)(i:ι)(p:P κ):
 pderiv i (lift (adjointRows A) p)=lift (adjointRows A) (annihilation (A i) p):=by
 classical
 induction p using MvPolynomial.induction_on with
 | C c=>simp [lift,annihilation_C]
 | add p q hp hq=>rw [map_add,map_add,hp,hq,annihilation_add,map_add]
 | mul_X p j hp=>
  rw [map_mul,pderiv_mul,hp,lift_X,derivative_creation,annihilation_mul,map_add,map_mul,map_mul]
  have H:annihilation (A i) (X j)=C (conj (A i j)):=by
   simp [annihilation,pderiv_X,Pi.single_apply,mul_ite]
  rw [H,show lift (adjointRows A) (C (conj (A i j)))=C (conj (A i j)) by simp [lift],adjointRows,lift_X]

theorem measured_lift_adjoint(A:ι→κ→ℂ)(p:P ι)(q:P κ):
 Gaussian.inner (lift A p) q=Gaussian.inner p (lift (adjointRows A) q):=by
 induction p using MvPolynomial.induction_on generalizing q with
 | C c=>rw [show lift A (C c)=C c by simp [lift],constant_vac,constant_vac,zero_lift]
 | add p r hp hr=>rw [map_add,Perturbative.BargmannTransport.inner_add_left,Perturbative.BargmannTransport.inner_add_left,hp,hr]
 | mul_X p i hp=>
  rw [mul_comm p,map_mul,lift_X,measured_ca,hp,actual_adjoint,derivative_adjoint_rows]

#print axioms measured_lift_adjoint
end AdS5CFT4.Protected.WickReal.Frame
