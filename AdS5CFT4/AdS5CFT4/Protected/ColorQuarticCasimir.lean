import AdS5CFT4.Protected.TraceColorWardGenerators

/-! The raw finite-color left-left and left-right quadratic
contractions give the two genuine charge-four scalar insertion
operators. Their lower-order terms are different: left-left has N
Euler whereas left-right has Tr Z times the single center derivative.
Both are expansions of the actual finite-coordinate derivations. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr centerDeriv)
open AdS5CFT4.Protected.GiantHHL.Color (euler adjacent alternating)
open scoped Classical
variable {N:ℕ}

def LLColor(F:P N):P N:=∑a:Fin N,∑b:Fin N,leftColor a b (leftColor b a F)
def LRColor(F:P N):P N:=∑a:Fin N,∑b:Fin N,leftColor a b (rightColor b a F)

lemma LLColor_term(a b:Fin N)(F:P N):
 leftColor a b (leftColor b a F)=
 (∑i:Fin N,X (a,i)*pderiv (a,i) F)+
 ∑i:Fin N,∑j:Fin N,X (a,j)*(X (b,i)*pderiv (b,j) (pderiv (a,i) F)):=by
 change leftColor a b (∑i:Fin N,X (b,i)*pderiv (a,i) F)=_
 rw [map_sum,←sum_add_distrib]
 apply sum_congr rfl;intro i hi
 rw [leftColor_product,leftColor_X,if_pos rfl]
 congr 1
 change X (b,i)*(∑j:Fin N,X (a,j)*pderiv (b,j) (pderiv (a,i) F))=_
 rw [mul_sum]
 apply sum_congr rfl;intro j hj;ring

lemma LRColor_term(a b:Fin N)(F:P N):
 leftColor a b (rightColor b a F)=X (a,a)*pderiv (b,b) F+
 ∑i:Fin N,∑j:Fin N,X (i,a)*(X (a,j)*pderiv (b,j) (pderiv (i,b) F)):=by
 change leftColor a b (∑i:Fin N,X (i,a)*pderiv (i,b) F)=_
 rw [map_sum]
 simp_rw [leftColor_product,leftColor_X,sum_add_distrib]
 have E:(∑i:Fin N,(if b=i then X (a,a) else 0)*pderiv (i,b) F)=X (a,a)*pderiv (b,b) F:=by
  rw [sum_eq_single b]
  · simp
  · intro i hi hne;simp [hne,Ne.symm hne]
  · simp
 rw [E]
 apply congrArg (fun K:P N=>X (a,a)*pderiv (b,b) F+K)
 apply sum_congr rfl;intro i hi
 change X (i,a)*(∑j:Fin N,X (a,j)*pderiv (b,j) (pderiv (i,b) F))=_
 rw [mul_sum]

lemma LLColor_leading(F:P N):
 (∑a:Fin N,∑b:Fin N,∑i:Fin N,∑j:Fin N,X (a,j)*(X (b,i)*pderiv (b,j) (pderiv (a,i) F)))=alternating F:=by
 unfold alternating
 -- order a,b,i,j -> a,j,b,i
 conv_lhs => arg 2;ext a;arg 2;ext b;rw [sum_comm]
 conv_lhs => arg 2;ext a;rw [sum_comm]

lemma LRColor_leading(F:P N):
 (∑a:Fin N,∑b:Fin N,∑i:Fin N,∑j:Fin N,X (i,a)*(X (a,j)*pderiv (b,j) (pderiv (i,b) F)))=adjacent F:=by
 unfold adjacent
 -- order a,b,i,j -> i,a,j,b
 conv_lhs => arg 2;ext a;rw [sum_comm]
 conv_lhs => rw [sum_comm]
 conv_lhs => arg 2;ext i;arg 2;ext a;rw [sum_comm]

lemma LLColor_number(F:P N):
 (∑a:Fin N,∑b:Fin N,∑i:Fin N,X (a,i)*pderiv (a,i) F)=(N:ℕ) • euler F:=by
 unfold euler
 simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,←smul_sum]

lemma LRColor_center(F:P N):
 (∑a:Fin N,∑b:Fin N,X (a,a)*pderiv (b,b) F)=tr N 1*centerDeriv F:=by
 rw [show tr N 1=∑a:Fin N,X (a,a) by simp [tr,AdS5CFT4.Protected.TraceSplit.mat,Matrix.trace,Matrix.diag_apply],centerDeriv,sum_mul]
 simp_rw [mul_sum]

theorem LLColor_actual(F:P N):LLColor F=N • euler F+alternating F:=by
 unfold LLColor
 simp_rw [LLColor_term,sum_add_distrib]
 rw [LLColor_number,LLColor_leading]

theorem LRColor_actual(F:P N):LRColor F=tr N 1*centerDeriv F+adjacent F:=by
 unfold LRColor
 simp_rw [LRColor_term,sum_add_distrib]
 rw [LRColor_center,LRColor_leading]

#print axioms LLColor_actual
#print axioms LRColor_actual
end AdS5CFT4.Protected.OneBridge
