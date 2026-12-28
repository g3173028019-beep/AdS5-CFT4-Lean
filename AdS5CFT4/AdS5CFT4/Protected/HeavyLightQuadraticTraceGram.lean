import AdS5CFT4.Protected.IndependentLightGaussianQuadratic
import AdS5CFT4.Protected.NormalLinearIsometry
noncomputable section
namespace AdS5CFT4.Protected.HeavyLightGram
open Finset Matrix MvPolynomial Gaussian
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
abbrev E(N:ℕ):=Fin N×Fin N
abbrev M(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev P(N:ℕ):=MvPolynomial (E N) ℂ
variable {N:ℕ}
lemma base(e f a b:E N):inner ((X e:P N)*X f) (X a*X b)=
 (if e=a∧f=b then 1 else 0)+(if e=b∧f=a then 1 else 0):=by
 unfold Gaussian.inner
 simpa [map_mul] using (IndependentLight.quadratic_entry_pair e f a b).2
def packet(c:E N→E N→ℂ):P N:=∑e,∑f,C (c e f)*(X e*X f)
lemma sieve(c:E N→E N→ℂ)(e f:E N):
 (∑a:E N,∑b:E N,c a b*((if e=a∧f=b then 1 else 0)+(if e=b∧f=a then 1 else 0):ℂ))=c e f+c f e:=by
 simp_rw [mul_add,sum_add_distrib]
 simp [ite_and,mul_ite,eq_comm]
theorem actual_packet_gram(c d:E N→E N→ℂ):inner (packet c) (packet d)=∑e:E N,∑f:E N,conj (c e f)*(d e f+d f e):=by
 unfold packet
 simp only [inner_sum_left]
 simp only [inner_scalarL,inner_sum_right,inner_scalarR,base]
 apply sum_congr rfl;intro e _;apply sum_congr rfl;intro f _
 calc
  _=conj (c e f)*(∑a:E N,∑b:E N,d a b*((if e=a∧f=b then 1 else 0)+(if e=b∧f=a then 1 else 0):ℂ)):=by
   simp only [Finset.mul_sum];apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
  _=_:=by rw [sieve]
def coeff(U V:M N)(e f:E N):ℂ:=U f.2 e.1*V e.2 f.1
def tracePacket(U V:M N):P N:=packet (coeff U V)
def light(x:E N→ℂ):M N:=fun i j=>x (i,j)
/-- Evaluated actual cyclic trace, not a symbolic packet label. -/
theorem actual_trace_eval(U V:M N)(x:E N→ℂ):eval x (tracePacket U V)=Matrix.trace (light x*(V*(light x*U))):=by
 unfold tracePacket packet coeff
 simp only [map_sum,map_mul,eval_C,eval_X,Fintype.sum_prod_type]
 change _=∑i:Fin N,(light x*(V*(light x*U))) i i
 simp only [Matrix.mul_apply,light]
 simp_rw [Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _;ring
def dot(U V:M N):ℂ:=∑i:Fin N,∑j:Fin N,conj (U i j)*V i j
lemma sum_separate(f g:Fin N→Fin N→ℂ):
 (∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,f l i*g j k)=(∑i:Fin N,∑j:Fin N,f i j)*(∑i:Fin N,∑j:Fin N,g i j):=by
 have H:(∑i:Fin N,∑l:Fin N,f l i)=(∑l:Fin N,∑i:Fin N,f l i):=sum_comm
 calc
  _=∑i:Fin N,(∑l:Fin N,f l i)*(∑j:Fin N,∑k:Fin N,g j k):=by
   apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;rw [mul_sum];apply sum_congr rfl;intro k _;rw [sum_mul]
  _=_:=by rw [←sum_mul,H]
lemma direct_gram(U V W Z:M N):
 (∑e:E N,∑f:E N,conj (coeff U V e f)*coeff W Z e f)=dot U W*dot V Z:=by
 unfold coeff dot
 simp only [Fintype.sum_prod_type,map_mul]
 calc
  _=(∑i:Fin N,∑j:Fin N,∑k:Fin N,∑l:Fin N,(conj (U l i)*W l i)*(conj (V j k)*Z j k)):=by
   apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro k _;apply sum_congr rfl;intro l _;ring
  _=_:=sum_separate _ _
lemma reverse_coeff(U V:M N)(e f:E N):coeff U V f e=coeff V U e f:=by unfold coeff;ring
/-- Original measured norm/overlap of two general trace insertions. -/
theorem actual_trace_gram(U V W Z:M N):inner (tracePacket U V) (tracePacket W Z)=dot U W*dot V Z+dot U Z*dot V W:=by
 unfold tracePacket;rw [actual_packet_gram]
 simp only [mul_add,sum_add_distrib]
 rw [direct_gram]
 have R:(∑e:E N,∑f:E N,conj (coeff U V e f)*coeff W Z f e)=dot U Z*dot V W:=by
   calc
    _=(∑e:E N,∑f:E N,conj (coeff U V e f)*coeff Z W e f):=by
     apply sum_congr rfl;intro e _;apply sum_congr rfl;intro f _;rw [reverse_coeff W Z e f]
    _=_:=direct_gram U V Z W
 rw [R]
lemma dot_one(U:M N):dot (1:M N) U=Matrix.trace U:=by simp [dot,Matrix.trace,Matrix.diag,Matrix.one_apply,ite_mul]
lemma one_dot(U:M N):dot U (1:M N)=conj (Matrix.trace U):=by simp [dot,Matrix.trace,Matrix.diag,Matrix.one_apply,mul_ite,map_sum]
lemma dot_id:dot (1:M N) (1:M N)=(N:ℂ):=by rw [dot_one];simp [Matrix.trace]
def crossedPacket(P0 U V:M N):P N:=tracePacket P0 1-tracePacket U V
theorem centered_crossed_gram(P0 U V:M N)(hU:Matrix.trace U=0)(hV:Matrix.trace V=0):
 inner (crossedPacket P0 U V) (crossedPacket P0 U V)=
 (N:ℂ)*dot P0 P0+conj (Matrix.trace P0)*Matrix.trace P0+dot U U*dot V V+dot U V*dot V U:=by
 unfold crossedPacket
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,actual_trace_gram,dot_id,one_dot,dot_one,hU,hV,map_zero,mul_zero,zero_mul,add_zero,zero_add]
 simp [Matrix.trace_one] <;>ring
#print axioms actual_trace_eval
#print axioms actual_trace_gram
#print axioms centered_crossed_gram
end AdS5CFT4.Protected.HeavyLightGram
