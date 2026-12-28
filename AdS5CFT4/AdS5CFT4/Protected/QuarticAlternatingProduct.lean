import AdS5CFT4.Protected.QuarticAlternatingTrace

/-! The same true alternating color operator on arbitrary products.
The cross derivative is a symmetric join biderivation. These
coordinate identities will evaluate the full centered SPO4 Hessian,
including terms from center subtraction and double-trace mixing. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (mat tr derivative_trace)
open AdS5CFT4.Protected.GiantHHL.Color (alternating)
open scoped Classical
variable {N:ℕ}

lemma four_swap(K:Fin N→Fin N→Fin N→Fin N→P N):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,K a b c d)=
 ∑c:Fin N,∑d:Fin N,∑a:Fin N,∑b:Fin N,K a b c d:=by
 calc
  _=∑a:Fin N,∑c:Fin N,∑b:Fin N,∑d:Fin N,K a b c d:=by
    apply sum_congr rfl;intro a ha;rw [sum_comm]
  _=∑c:Fin N,∑a:Fin N,∑b:Fin N,∑d:Fin N,K a b c d:=by rw [sum_comm]
  _=∑c:Fin N,∑a:Fin N,∑d:Fin N,∑b:Fin N,K a b c d:=by
    apply sum_congr rfl;intro c hc;apply sum_congr rfl;intro a ha;rw [sum_comm]
  _=_:=by apply sum_congr rfl;intro c hc;rw [sum_comm]

lemma cross_symmetric(F G:P N):altCross F G=altCross G F:=by
 unfold altCross
 rw [four_swap]
 apply sum_congr rfl;intro c hc;apply sum_congr rfl;intro d hd
 apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb
 ring

lemma cross_product(F G H:P N):altCross (F*G) H=F*altCross G H+G*altCross F H:=by
 unfold altCross
 have E(a b c d:Fin N):X (a,b)*X (c,d)*pderiv (a,d) (F*G)*pderiv (c,b) H=
 F*(X (a,b)*X (c,d)*pderiv (a,d) G*pderiv (c,b) H)+G*(X (a,b)*X (c,d)*pderiv (a,d) F*pderiv (c,b) H):=by
  rw [pderiv_mul];ring
 simp_rw [E,sum_add_distrib,←mul_sum]

theorem alternating_product(F G:P N):
 alternating (F*G)=F*alternating G+G*alternating F+2*altCross F G:=by
 have E(a b c d:Fin N):X (a,b)*(X (c,d)*pderiv (c,b) (pderiv (a,d) (F*G)))=
    F*(X (a,b)*(X (c,d)*pderiv (c,b) (pderiv (a,d) G)))+
    G*(X (a,b)*(X (c,d)*pderiv (c,b) (pderiv (a,d) F)))+
    X (a,b)*X (c,d)*pderiv (a,d) F*pderiv (c,b) G+
    X (a,b)*X (c,d)*pderiv (a,d) G*pderiv (c,b) F:=by
  rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul];ring
 unfold alternating
 simp_rw [E,sum_add_distrib,←mul_sum]
 change _+altCross F G+altCross G F=_+2*altCross F G
 rw [cross_symmetric G F]
 ring

lemma four_loop_trace(k l:ℕ):
 (∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,X (a,b)*X (c,d)*(mat N^k) d a*(mat N^l) b c)=tr N (k+l+2):=by
 rw [tr,show mat N^(k+l+2)=mat N*(mat N^l*(mat N*(mat N^k))) by
     rw [←pow_succ',←pow_add,←pow_succ'];congr 1;omega]
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_sum]
 apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb
 apply sum_congr rfl;intro c hc;apply sum_congr rfl;intro d hd
 change X (a,b)*X (c,d)*(mat N^k) d a*(mat N^l) b c=X (a,b)*((mat N^l) b c*(X (c,d)*(mat N^k) d a))
 ring

theorem cross_trace(k l:ℕ):altCross (tr N (k+1)) (tr N (l+1))=((k+1)*(l+1)) • tr N (k+l+2):=by
 unfold altCross
 simp_rw [derivative_trace,nsmul_eq_mul]
 have E(a b c d:Fin N):X (a,b)*X (c,d)*(((k+1:ℕ):P N)*(mat N^k) d a)*(((l+1:ℕ):P N)*(mat N^l) b c)=
  (((k+1:ℕ):P N)*((l+1:ℕ):P N))*(X (a,b)*X (c,d)*(mat N^k) d a*(mat N^l) b c):=by ring
 simp_rw [E,←mul_sum,four_loop_trace]
 push_cast
 rfl

lemma alternating_C(z:ℂ)(F:P N):alternating (C z*F)=C z*alternating F:=by
 unfold alternating
 simp only [pderiv_C_mul]
 have E(a b c d:Fin N):X (a,b)*(X (c,d)*(C z*pderiv (c,b) (pderiv (a,d) F)))=
  C z*(X (a,b)*(X (c,d)*pderiv (c,b) (pderiv (a,d) F))):=by ring
 simp_rw [E,←mul_sum]

lemma alternating_add(F G:P N):alternating (F+G)=alternating F+alternating G:=by simp [alternating,mul_add,sum_add_distrib]
lemma alternating_sub(F G:P N):alternating (F-G)=alternating F-alternating G:=by simp [alternating,mul_sub,sum_sub_distrib]

#print axioms alternating_product
#print axioms cross_trace
#print axioms alternating_C
end AdS5CFT4.Protected.OneBridge
