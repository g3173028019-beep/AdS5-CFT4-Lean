import AdS5CFT4.Protected.SO6SingletMixedJoin
/-! Two independent single-trace SO6 invariants and the exact
two-double-trace source subspace. The evaluation map imposes
the true SU(N) trace-free condition after differentiating. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def blocked(a b:F):P ι:=tr [a,a,b,b]
def alternating(a b:F):P ι:=tr [a,b,a,b]
def A:P ι:=∑a:F,∑b:F,blocked a b
def B:P ι:=∑a:F,∑b:F,alternating a b
def C2:P ι:=K*K
def E2:P ι:=∑a:F,∑b:F,T a b*T a b

lemma square_bracket_trace {R:Type*}[CommRing R](X Y:Matrix ι ι R):
 ((X*Y-Y*X)*(X*Y-Y*X)).trace=2*((X*Y*(X*Y)).trace-(X*X*(Y*Y)).trace):=by
 have H:(X*Y*(Y*X)).trace=(X*X*(Y*Y)).trace:=by
  rw [show X*Y*(Y*X)=X*(Y*Y*X) by simp only [Matrix.mul_assoc],Matrix.trace_mul_comm]
  rw [show Y*Y*X*X=Y*Y*(X*X) by simp only [Matrix.mul_assoc],Matrix.trace_mul_comm]
 have J:(Y*X*(X*Y)).trace=(X*X*(Y*Y)).trace:=by
  rw [show Y*X*(X*Y)=(Y*X*X)*Y by simp only [Matrix.mul_assoc],Matrix.trace_mul_comm (Y*X*X) Y]
  rw [show Y*(Y*X*X)=Y*Y*(X*X) by simp only [Matrix.mul_assoc],Matrix.trace_mul_comm]
 have L:(Y*X*(Y*X)).trace=(X*Y*(X*Y)).trace:=by
  rw [show Y*X*(Y*X)=Y*(X*Y*X) by simp only [Matrix.mul_assoc],Matrix.trace_mul_comm]
  congr 1;simp only [Matrix.mul_assoc]
 simp only [sub_mul,mul_sub,Matrix.trace_sub,H,J,L]
 ring

set_option maxHeartbeats 500000 in
lemma comm_trace_pair(a b:F):
 (bracket (field (ι:=ι) a) (field b)*bracket (field a) (field b)).trace=
 2*(alternating a b-blocked a b):=by
 simp only [bracket,square_bracket_trace]
 unfold alternating blocked tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Matrix.mul_assoc]

lemma comm_trace_sum:
 (∑a:F,∑b:F,(bracket (field (ι:=ι) a) (field b)*bracket (field a) (field b)).trace)=
 2*(B-A:P ι):=by
 simp only [comm_trace_pair,mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum,A,B]

lemma pair_output(a b:F):
 (bracket (field (ι:=ι) a) (field b)*
  (bracket (grad6 a (K:P ι)) (grad6 b (K:P ι))+bracket (grad6 a (K:P ι)) (grad6 b (K:P ι)))).trace=
 8*(bracket (field (ι:=ι) a) (field b)*bracket (field a) (field b)).trace:=by
 simp only [grad_K,bracket,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub]
 ring

lemma mixed_output(q b:F):
 (bracket (field (ι:=ι) q) (grad6 b (K:P ι))*bracket (field q) (grad6 b (K:P ι))).trace=
 4*(bracket (field (ι:=ι) q) (field b)*bracket (field q) (field b)).trace:=by
 simp only [grad_K,bracket,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub]
 ring

lemma mixed_add(f g:P ι):scalarLengthTwoOperator (f+g)=scalarLengthTwoOperator f+scalarLengthTwoOperator g:=by
 simp only [scalarLengthTwoOperator,mixedNormal,map_add,mul_add,Finset.sum_add_distrib]

lemma mixed_sum {α:Type*}(s:Finset α)(f:α→P ι):
 scalarLengthTwoOperator (∑i∈s,f i)=∑i∈s,scalarLengthTwoOperator (f i):=by
 induction s using Finset.induction with
 | empty=>simp [scalarLengthTwoOperator,mixedNormal]
 | insert a s H ih=>simp [H,mixed_add,ih]

theorem K_squared_join(φ:P ι→+*ℂ)(tracefree:∀s:F,φ (field s).trace=0):
 φ (fullVertex C2)=24*(Fintype.card ι:ℂ)*φ C2+24*φ (A-B):=by
 have HK:φ (scalarLengthTwoOperator K)=12*(Fintype.card ι:ℂ)*φ K:=by
  simpa only [K,T,mixed_sum] using konishi_actual_finite_color φ tracefree
 unfold fullVertex C2
 rw [vertex_product,mixed_vertex_product,comm_on_K]
 simp only [pair_output,mixed_output,←Finset.mul_sum,comm_trace_sum,zero_mul,mul_zero,zero_add,map_add,map_sub,map_mul,map_zero,map_ofNat,HK]
 ring

#print axioms comm_trace_sum
#print axioms K_squared_join
end AdS5CFT4.Protected.SixSinglet
