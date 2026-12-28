import AdS5CFT4.Protected.MixedTensorFourContact
import AdS5CFT4.Protected.GravitonStressVertex

/-! Equal-pair (22)(pp) Maxwell and Einstein local exchange solutions.
The first source is the true previously solved two-BF-scalar current
or stress, the other vertex is the actual arbitrary-charge scalar
current/stress (mass p(p−4)). All derivative components are read from
the real AdS5 frame. Unlike the crossed massive spin-two channel,
this has an additional single-mark mass contact in the trace term. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.EqualPair
open Real Filter VectorExchange
open AdS5CFT4.Protected.Witten.Graviton
open AdS5CFT4.Protected.Witten.Graviton.MixedTensor (Gₚ dot_Gₚ pval)

def pairP(n:ℕ)(c e x:P):ℝ:=(VectorExchange.K x c)^(n+2)*(VectorExchange.K x e)^(n+2)
def currentP(n:ℕ)(c e x:P)(i:I):ℝ:=
 (VectorExchange.K x e)^(n+2)*Gₚ n c x i-(VectorExchange.K x c)^(n+2)*Gₚ n e x i
def trueVector(n:ℕ)(a b c e x:P):ℝ:=inner5 (currentP n c e x) (potential a b x)
lemma current_eval(n:ℕ){x c e:P}(hz:0<x 0)(hc:c 0=0)(he:e 0=0)(i:I):currentP n c e x i=pval n*pairP n c e x*(v x c i-v x e i):=by
 unfold currentP Gₚ pairP
 rw [MixedTensor.kg_grad n hz hc,MixedTensor.kg_grad n hz he];ring
lemma actual_vector_contraction(n:ℕ){x a b c e:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hc:c 0=0)(he:e 0=0):
 trueVector n a b c e x= -pval n/(2*Q a b)*(S a b x*pairP n c e x)*
  (mark a c x-mark a e x-mark b c x+mark b e x):=by
 have E(i:I):currentP n c e x i*potential a b x i=
  (pval n*pairP n c e x*S a b x/(4*Q a b))*((v x c i-v x e i)*(v x a i-v x b i)):=by
  rw [current_eval n hz hc he];unfold potential grad S;ring
 unfold trueVector inner5;simp_rw [E,←Finset.mul_sum];simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]
 let k:=pval n*pairP n c e x*S a b x/(4*Q a b)
 change k*inner5 (v x c) (v x a)-k*inner5 (v x e) (v x a)-(k*inner5 (v x c) (v x b)-k*inner5 (v x e) (v x b))=_
 rw [dot_comm (v x c) (v x a),dot_comm (v x c) (v x b),dot_comm (v x e) (v x a),dot_comm (v x e) (v x b),
     gradient_dot hz ha hc,gradient_dot hz hb hc,gradient_dot hz ha he,gradient_dot hz hb he]
 unfold k mark S;ring

def lagP(n:ℕ)(c e x:P):ℝ:=inner5 (Gₚ n c x) (Gₚ n e x)+pval n*(pval n-4)*pairP n c e x
def matterP(n:ℕ)(c e x:P)(i j:I):ℝ:=Gₚ n c x i*Gₚ n e x j+Gₚ n e x i*Gₚ n c x j-del i j*lagP n c e x
def trueTensor(n:ℕ)(a b c e x:P):ℝ:=∑i:I,∑j:I,metric a b x i j*matterP n c e x i j
lemma lag_eval(n:ℕ){x c e:P}(hz:0<x 0)(hc:c 0=0)(he:e 0=0):
 lagP n c e x=2*pval n*(pval n-2)*pairP n c e x-2*(pval n)^2*pairP n c e x*mark c e x:=by
 rw [lagP,dot_Gₚ n _ hz he,dot_comm (Gₚ n c x) (v x e),dot_Gₚ n _ hz hc,dot_comm (v x e) (v x c),gradient_dot hz hc he]
 unfold mark S pairP;ring

private lemma traceDot(d:P):(∑i:I,∑j:I,del j i*d j*d i)=inner5 d d:=by simp_rw [←Finset.sum_mul,delta_contract];rfl
lemma tensor_contraction(n:ℕ)(a b c e x:P):
 trueTensor n a b c e x=H a b x*(2*inner5 (D a b x) (Gₚ n c x)*inner5 (D a b x) (Gₚ n e x)-lagP n c e x*inner5 (D a b x) (D a b x)):=by
 let d:=D a b x
 have E(i j:I):metric a b x i j*matterP n c e x i j=H a b x*
  ((d i*Gₚ n c x i)*(d j*Gₚ n e x j)+(d i*Gₚ n e x i)*(d j*Gₚ n c x j)-lagP n c e x*(del j i*d j*d i)):=by
  unfold metric matterP d;rw [del_symm j i];ring
 unfold trueTensor;simp_rw [E,←Finset.mul_sum];simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
 rw [traceDot];simp only [←Finset.sum_mul,inner5,d];ring

theorem actual_tensor_contraction(n:ℕ){x a b c e:P}(hz:0<x 0)(ha:a 0=0)(hb:b 0=0)(hc:c 0=0)(he:e 0=0):
 trueTensor n a b c e x= -8*(pval n)^2/(3*Q a b)*(S a b x*pairP n c e x)*
  ((mark b c x-mark a c x)*(mark b e x-mark a e x)+mark a b x*mark c e x) +
  (8*pval n*(pval n-2)/(3*Q a b))*(S a b x*pairP n c e x)*mark a b x:=by
 rw [tensor_contraction,dot_Gₚ n _ hz hc,dot_Gₚ n _ hz he,D_dot hz ha hb hc,D_dot hz ha hb he,lag_eval n hz hc he,DD hz ha hb]
 unfold H pairP C mark S;ring
#print axioms actual_vector_contraction
#print axioms actual_tensor_contraction
end AdS5CFT4.Protected.Witten.Graviton.EqualPair
