import AdS5CFT4.Perturbative.BargmannTransport
/-! # Unitary linear substitutions preserve the *original* Bargmann Gram
Use the measured adjoint of one complex coordinate. The proof is polynomial,
so neither diagonalizability of a nonnormal adjoint nor independence of
the traces is assumed. Arbitrary orthonormal rows are allowed. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.Frame
open MvPolynomial Finset MeasureTheory
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate Classical
variable {ι κ:Type*}[Fintype ι][Fintype κ]
abbrev P (ι:Type*):=MvPolynomial ι ℂ
def creation (a:κ→ℂ):P κ:=∑i,C (a i)*X i
def annihilation (a:κ→ℂ)(p:P κ):P κ:=∑i,C (conj (a i))*pderiv i p
def pairing (a b:κ→ℂ):ℂ:=∑i,conj (a i)*b i
def lift (A:ι→κ→ℂ):P ι→ₐ[ℂ]P κ:=aeval (fun i=>creation (A i))
def orthogonal [DecidableEq ι](A:ι→κ→ℂ):Prop:=∀i j,pairing (A i) (A j)=if j=i then 1 else 0

lemma inner_scalarL (a:ℂ)(p q:P κ):Gaussian.inner (C a*p) q=conj a*Gaussian.inner p q:=by
 unfold Gaussian.inner;rw [←integral_const_mul]
 congr 1;funext x;simp [mul_assoc]
lemma inner_scalarR (a:ℂ)(p q:P κ):Gaussian.inner p (C a*q)=a*Gaussian.inner p q:=by
 unfold Gaussian.inner;rw [←integral_const_mul]
 congr 1;funext x;simp;ring
lemma measured_ca (a:κ→ℂ)(p q:P κ):Gaussian.inner (creation a*p) q=Gaussian.inner p (annihilation a q):=by
 unfold creation annihilation
 simp only [sum_mul,inner_sum_left,inner_sum_right,mul_assoc,inner_scalarL,inner_scalarR,actual_adjoint]
lemma annihilation_C (a:κ→ℂ)(c:ℂ):annihilation a (C c)=0:=by simp [annihilation]
lemma annihilation_add (a:κ→ℂ)(p q:P κ):annihilation a (p+q)=annihilation a p+annihilation a q:=by
 simp [annihilation,mul_add,sum_add_distrib]
lemma annihilation_mul (a:κ→ℂ)(p q:P κ):annihilation a (p*q)=annihilation a p*q+p*annihilation a q:=by
 unfold annihilation;rw [sum_mul,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro i _;rw [pderiv_mul];ring
lemma derivative_creation(a:κ→ℂ)(i:κ):pderiv i (creation a)=C (a i):=by
 classical
 simp [creation,map_sum,pderiv_C_mul,pderiv_X,Pi.single_apply,mul_ite]
lemma lower_creation (a b:κ→ℂ):annihilation a (creation b)=C (pairing a b):=by
 simp [annihilation,pairing,derivative_creation,map_sum,map_mul]
lemma constant_vac(c:ℂ)(p:P κ):Gaussian.inner (C c) p=conj c*constantCoeff p:=by
 rw [Gaussian.inner_coeff]
 by_cases h:c=0
 · subst c;simp
 · classical
   simp [support_C,coeff_C,h,Gaussian.multiplicity,constantCoeff_eq]
lemma zero_lift (A:ι→κ→ℂ)(p:P ι):constantCoeff (lift A p)=constantCoeff p:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [lift]
 | add p q hp hq=>simp [map_add,hp,hq]
 | mul_X p j hp=>simp [lift,map_mul,creation,map_sum]
lemma lower_lift [DecidableEq ι](A:ι→κ→ℂ)(H:orthogonal A)(i:ι)(p:P ι):
 annihilation (A i) (lift A p)=lift A (pderiv i p):=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp [lift,annihilation_C]
 | add p q hp hq=>simp [map_add,annihilation_add,hp,hq]
 | mul_X p j hp=>
   rw [map_mul,annihilation_mul,hp,pderiv_mul,map_add,map_mul,map_mul]
   have l:lift A (X j)=creation (A j):=aeval_X _ _
   rw [l,lower_creation,H i j,pderiv_X,Pi.single_apply]
   split <;> simp_all
theorem measured_isometry [DecidableEq ι](A:ι→κ→ℂ)(H:orthogonal A)(p q:P ι):
 Gaussian.inner (lift A p) (lift A q)=Gaussian.inner p q:=by
 induction p using MvPolynomial.induction_on generalizing q with
 | C c=>rw [show lift A (C c)=C c by simp [lift],constant_vac,constant_vac,zero_lift]
 | add p r hp hr=>rw [map_add,Perturbative.BargmannTransport.inner_add_left,Perturbative.BargmannTransport.inner_add_left,hp,hr]
 | mul_X p i hp=>
   rw [mul_comm p,map_mul,show lift A (X i)=creation (A i) from aeval_X _ _,
     measured_ca,lower_lift A H,hp,actual_adjoint]
end AdS5CFT4.Protected.WickReal.Frame
#print axioms AdS5CFT4.Protected.WickReal.Frame.measured_isometry
