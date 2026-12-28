import AdS5CFT4.Protected.InternalTTActualHarmonic
import AdS5CFT4.Protected.IIBExternalAngularGradient
/-! Actual two-scalar angular derivative current coupled to the
selected internal TT metric. The two degree-two scalar harmonics
are independent anti-null polarizations in the first and second
complex planes. The contraction is on the genuine sphere tangent
gradient, not on a substituted scalar eigenvalue. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT.Cubic
open Complex Finset
open AdS5CFT4.Protected.KK.ThreeForm
open InternalTwo
open scoped ComplexConjugate

def a6:Pol:=![1,I,0,0,0,0]
def b6:Pol:=![0,0,1,I,0,0]
def ac6:Pol:=![1,-I,0,0,0,0]
def bc6:Pol:=![0,0,1,-I,0,0]
def A(x:Chart6):ℂ:=linC a6 x
def B(x:Chart6):ℂ:=linC b6 x
def V(x:Chart6)(i:Axis):ℂ:=A x*b6 i-B x*a6 i
def harmonic(c:Pol)(k:ℕ)(x:Chart6):ℂ:=(linC c x)^k
def ambientGrad(c:Pol)(k:ℕ)(x:Chart6)(i:Axis):ℂ:=pd6 (harmonic c k) x i
def tangentGrad(c:Pol)(k:ℕ)(x:Chart6)(i:Axis):ℂ:=
 ambientGrad c k x i-(x i:ℂ)*normalComponent x (ambientGrad c k x)

lemma actual_derivative(c:Pol)(k:ℕ)(x:Chart6)(i:Axis):
 ambientGrad c (k+1) x i=((k:ℂ)+1)*(linC c x)^k*c i:=by
 unfold ambientGrad pd6 harmonic
 rw [((linC c).hasFDerivAt (x:=x) |>.pow (k+1)).fderiv]
 simp [nsmul_eq_mul,linC_basis]

lemma a_read(x:Chart6):A x=(x 0:ℂ)+I*x 1:=by
 unfold A;rw [linC_read];norm_num [a6,Fin.sum_univ_succ]
lemma b_read(x:Chart6):B x=(x 2:ℂ)+I*x 3:=by
 unfold B;rw [linC_read];norm_num [b6,Fin.sum_univ_succ]
lemma ac_read(x:Chart6):linC ac6 x=conj (A x):=by
 rw [linC_read,a_read];norm_num [ac6,Fin.sum_univ_succ] <;>ring
lemma bc_read(x:Chart6):linC bc6 x=conj (B x):=by
 rw [linC_read,b_read];norm_num [bc6,Fin.sum_univ_succ] <;>ring

lemma tangent(x:Chart6):(∑i:Axis,(x i:ℂ)*V x i)=0:=by
 unfold V
 rw [a_read,b_read]
 norm_num [a6,b6,Fin.sum_univ_succ];ring
lemma null(x:Chart6):(∑i:Axis,V x i*V x i)=0:=by
 unfold V
 norm_num [a6,b6,Fin.sum_univ_succ]
 ring_nf
 simp [I_sq]
lemma dot_ac(x:Chart6):(∑i:Axis,V x i*ac6 i)= -2*B x:=by
 norm_num [V,a6,b6,ac6,Fin.sum_univ_succ,I_sq];ring_nf;simp [I_sq];ring
lemma dot_bc(x:Chart6):(∑i:Axis,V x i*bc6 i)=2*A x:=by
 norm_num [V,a6,b6,bc6,Fin.sum_univ_succ,I_sq];ring_nf;simp [I_sq];ring

lemma tangent_contraction(c:Pol)(k:ℕ)(x:Chart6):
 (∑i:Axis,V x i*tangentGrad c (k+1) x i)=
 ((k:ℂ)+1)*(linC c x)^k*(∑i:Axis,V x i*c i):=by
 unfold tangentGrad
 simp_rw [actual_derivative]
 have E(i:Axis):V x i*(((k:ℂ)+1)*(linC c x)^k*c i-(x i:ℂ)*normalComponent x (ambientGrad c (k+1) x))=
   (((k:ℂ)+1)*(linC c x)^k)*(V x i*c i)-(x i:ℂ)*V x i*normalComponent x (ambientGrad c (k+1) x):=by ring
 simp_rw [E]
 rw [sum_sub_distrib,←mul_sum,←sum_mul,tangent,zero_mul,sub_zero]

def angularVertex(k m:ℕ)(x:Chart6):ℂ:=
 ∑i:Axis,∑j:Axis,(V x i*V x j)*tangentGrad ac6 k x i*tangentGrad bc6 m x j

lemma angular_product(k m:ℕ)(x:Chart6):
 angularVertex k m x=(∑i:Axis,V x i*tangentGrad ac6 k x i)*
 (∑j:Axis,V x j*tangentGrad bc6 m x j):=by
 unfold angularVertex
 rw [sum_mul]
 simp_rw [mul_sum]
 apply sum_congr rfl;intro i _
 apply sum_congr rfl;intro j _;ring

theorem actual_degree_two_vertex(x:Chart6):
 angularVertex 2 2 x=(-16:ℂ)*(normSq (A x)*normSq (B x):ℝ):=by
 rw [angular_product,tangent_contraction ac6 1,tangent_contraction bc6 1,
   dot_ac,dot_bc,ac_read,bc_read]
 push_cast
 rw [normSq_eq_conj_mul_self,normSq_eq_conj_mul_self]
 ring

theorem actual_degree_one_vertex(x:Chart6):
 angularVertex 1 1 x= -4*A x*B x:=by
 rw [angular_product,tangent_contraction ac6 0,tangent_contraction bc6 0,dot_ac,dot_bc]
 norm_num;ring

theorem actual_tensor_hermitian_norm(x:Chart6):
 (∑i:Axis,∑j:Axis,normSq (V x i*V x j))=
   4*(normSq (A x)+normSq (B x))^2:=by
 simp_rw [normSq_mul,←mul_sum,←sum_mul]
 have E:(∑i:Axis,normSq (V x i))=2*(normSq (A x)+normSq (B x)):=by
   norm_num [V,a6,b6,Fin.sum_univ_succ,normSq_mul,normSq_I,normSq_neg]
   ring
 rw [E];ring

#print axioms actual_degree_two_vertex
#print axioms actual_degree_one_vertex
#print axioms actual_tensor_hermitian_norm
end AdS5CFT4.Protected.KK.InternalTT.Cubic
