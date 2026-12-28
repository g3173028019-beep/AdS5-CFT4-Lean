import AdS5CFT4.Protected.SO6SingletCommJoin
/-! The second BKS vertex has two same-flavor derivatives and
two output fields of a summed flavor. Its cross-trace join
uses exact ordered color-unit completeness, not a planar rule. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open AdS5CFT4.Perturbative.SO6 (unit)
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def contracted(q b:F)(a c:ι)(f:P ι):P ι:=
 ∑i:ι,∑j:ι,dA q (unit a c) i j*pderiv (b,i,j) f

lemma contracted_trace(q b:F)(a c:ι)(f:P ι):
 contracted q b a c f=(bracket (field q) (grad6 b f)) c a:=by
 have T:contracted q b a c f=(dA q (unit a c)*grad6 b f).trace:=by
   unfold contracted Matrix.trace
   simp only [Matrix.diag_apply,Matrix.mul_apply,grad6,pcolor]
 rw [T,dA,lift_unit]
 have C: (bracket (unit a c) (field q)*grad6 b f).trace=
      ((unit a c:Matrix ι ι (P ι))*bracket (field q) (grad6 b f)).trace:=by
   simp only [bracket,sub_mul,mul_sub,Matrix.trace_sub,Matrix.mul_assoc]
   rw [Matrix.trace_mul_comm (field q) ((unit a c:Matrix ι ι (P ι))*grad6 b f)]
   simp [Matrix.mul_assoc]
 rw [C]
 simp [unit,Matrix.trace_single_mul]

lemma contracted_join(q b:F)(f g:P ι):
 (∑a:ι,∑c:ι,contracted q b a c f*contracted q b c a g)=
 (bracket (field q) (grad6 b f)*bracket (field q) (grad6 b g)).trace:=by
 simp_rw [contracted_trace]
 unfold Matrix.trace
 simp only [Matrix.diag_apply,Matrix.mul_apply]
 rw [Finset.sum_comm]

theorem mixed_raw_product(q b:F)(f g:P ι):
 mixedNormal q b (f*g)=g*mixedNormal q b f+f*mixedNormal q b g+
  (∑a:ι,∑c:ι,contracted q b a c f*contracted q b c a g)+
  (∑a:ι,∑c:ι,contracted q b a c g*contracted q b c a f):=by
 have E(a c:ι)(u v:P ι):contracted q b a c u*contracted q b c a v=
    ∑i:ι,∑j:ι,∑k:ι,∑l:ι,
     (dA q (unit a c) i j*pderiv (b,i,j) u)*(dA q (unit c a) k l*pderiv (b,k,l) v):=by
   unfold contracted
   simp_rw [Finset.sum_mul]
   simp_rw [Finset.mul_sum]
 simp_rw [E]
 simp only [mixedNormal,pderiv_mul,map_add,Finset.mul_sum,
   ←Finset.sum_add_distrib]
 apply sum_congr rfl
 intro a _
 apply sum_congr rfl
 intro c _
 apply sum_congr rfl
 intro i _
 apply sum_congr rfl
 intro j _
 apply sum_congr rfl
 intro k _
 apply sum_congr rfl
 intro l _
 ring

theorem mixed_product(q b:F)(f g:P ι):
 mixedNormal q b (f*g)=g*mixedNormal q b f+f*mixedNormal q b g+
  2*(bracket (field q) (grad6 b f)*bracket (field q) (grad6 b g)).trace:=by
 rw [mixed_raw_product,contracted_join,contracted_join,
  Matrix.trace_mul_comm (bracket (field q) (grad6 b g)) (bracket (field q) (grad6 b f))]
 ring

theorem mixed_vertex_product(f g:P ι):
 scalarLengthTwoOperator (f*g)=
 g*scalarLengthTwoOperator f+f*scalarLengthTwoOperator g-
  ∑q:F,∑b:F,(bracket (field q) (grad6 b f)*bracket (field q) (grad6 b g)).trace:=by
 unfold scalarLengthTwoOperator
 simp only [mixed_product,Finset.sum_add_distrib,←Finset.mul_sum]
 have D:(MvPolynomial.C (1/2:ℂ):P ι)*2=1:=by
   rw [←map_ofNat (MvPolynomial.C:ℂ→+*P ι) 2,←map_mul];norm_num
 linear_combination -(∑q:F,∑b:F,(bracket (field q) (grad6 b f)*bracket (field q) (grad6 b g)).trace)*D

#print axioms mixed_raw_product
#print axioms mixed_vertex_product
end AdS5CFT4.Protected.SixSinglet
