import AdS5CFT4.Perturbative.SO6FiniteLengthTwo
/-! First normal-ordered term of the actual real SO(6) scalar
one-loop dilatation generator (BKS hep-th/0303060 Eq. 2.20).
The six real species and finite color derivatives are original;
no restriction to a holomorphic two-letter sector. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev F:=Fin 6
abbrev P(ι:Type*):=Q ι

def T(s t:F):P ι:=tr [s,t]
def K:P ι:=∑s:F,T s s
def grad6(b:F)(f:P ι):Matrix ι ι (P ι):=fun i j=>pcolor b i j f
def dComm(a b:F)(f:P ι):Matrix ι ι (P ι):=fun i j=>antisymDerivative a b i j f
def commVertex(f:P ι):P ι:=-∑a:F,∑b:F,(bracket (field a) (field b)*dComm a b f).trace
def fullVertex(f:P ι):P ι:=commVertex f+scalarLengthTwoOperator f

theorem grad_pair(b s t:F):
 grad6 b (T s t:P ι)=(if b=s then field t else 0)+(if b=t then field s else 0):=by
 apply Matrix.ext
 intro i j
 rw [grad6,T,first_partial,Matrix.add_apply]
 split_ifs <;>rfl

theorem grad_K(b:F):grad6 b (K:P ι)=field b+field b:=by
 apply Matrix.ext
 intro i j
 unfold K grad6
 simp_rw [pcolor,map_sum]
 change (∑s:F,pcolor b i j (tr [s,s]))=_
 simp [first_partial,Finset.sum_add_distrib,eq_comm]

lemma comm_pair_zero(a b s t:F):dComm a b (T s t:P ι)=0:=by
 apply Matrix.ext
 intro i j
 exact antisym_length_two a b s t i j

lemma comm_K_zero(a b:F):dComm a b (K:P ι)=0:=by
 apply Matrix.ext
 intro i j
 unfold dComm antisymDerivative K T
 simp only [pcolor,map_sum,←Finset.sum_sub_distrib]
 rw [Finset.sum_comm]
 change (∑s:F,antisymDerivative a b i j (tr [s,s]))=0
 simp [antisym_length_two]

theorem comm_product(a b:F)(f g:P ι):
 dComm a b (f*g)=g•dComm a b f+f•dComm a b g+
  (bracket (grad6 a f) (grad6 b g)+bracket (grad6 a g) (grad6 b f)):=by
 apply Matrix.ext
 intro i j
 simp only [dComm,antisymDerivative,pcolor, pderiv_mul,map_add,Matrix.add_apply,
  Matrix.smul_apply,smul_eq_mul,bracket,Matrix.sub_apply,Matrix.mul_apply,grad6,
  Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 apply sum_congr rfl
 intro k _
 ring

theorem vertex_product(f g:P ι):
 commVertex (f*g)=g*commVertex f+f*commVertex g-
  ∑a:F,∑b:F,(bracket (field a) (field b)*
   (bracket (grad6 a f) (grad6 b g)+bracket (grad6 a g) (grad6 b f))).trace:=by
 simp only [commVertex,comm_product,mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
   smul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum]
 ring

theorem comm_on_pair(s t:F):commVertex (T s t:P ι)=0:=by
 simp [commVertex,comm_pair_zero]
theorem comm_on_K:commVertex (K:P ι)=0:=by
 simp [commVertex,comm_K_zero]

#print axioms comm_product
#print axioms vertex_product
end AdS5CFT4.Protected.SixSinglet
