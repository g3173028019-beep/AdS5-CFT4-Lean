import AdS5CFT4.Protected.SO6SingletCompleteRows
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def partA(s:F):P ι:=∑t:F,blocked s t
def partB(s:F):P ι:=∑t:F,alternating s t
def partC(s:F):P ι:=T s s*K
def partE(s:F):P ι:=∑t:F,T s t*T s t
lemma Hsub20(f g:P ι):fullVertex (f-g)=fullVertex f-fullVertex g:=by
 apply eq_sub_of_add_eq
 rw [←full_add,sub_add_cancel]
lemma adj20(φ:P ι→+*ℂ)(s:F):adjVal φ s=φ (partC s)+(Fintype.card ι:ℂ)*φ (partA s):=by
 unfold adjVal partC partA K
 simp only [map_mul,map_sum,Finset.sum_add_distrib,←Finset.mul_sum]
 simp_rw [show ∀q:F, (blocked q s:P ι)=blocked s q from fun q=>blocked_symm q s,←Finset.sum_mul]
 ring
lemma opp20(φ:P ι→+*ℂ)(s:F):oppVal φ s=φ (partE s):=by
 unfold oppVal partE T
 simp only [map_sum,map_mul,pow_two]
 apply Finset.sum_congr rfl
 intro q _
 rw [show (tr [q,s]:P ι)=tr [s,q] by simpa only [tr,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using Matrix.trace_mul_comm (field (ι:=ι) q) (field s)]
lemma partA_comm20(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s:F):
 φ (commVertex (partA s))=4*(Fintype.card ι:ℂ)*(φ (partA s)-φ (partB s)):=by
 unfold partA partB
 simp_rw [comm_sum6,map_sum,comm_blocked φ T₀,map_sub,←Finset.mul_sum,Finset.sum_sub_distrib]
lemma partB_comm20(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s:F):
 φ (commVertex (partB s))=8*(Fintype.card ι:ℂ)*(φ (partB s)-φ (partA s)):=by
 unfold partA partB
 simp_rw [comm_sum6,map_sum,comm_alternating φ T₀,map_sub,←Finset.mul_sum,Finset.sum_sub_distrib]
lemma partA_mixed20(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s:F):
 φ (scalarLengthTwoOperator (partA s))=(∑t:F,adjVal φ t)+8*adjVal φ s-4*oppVal φ s:=by
 unfold partA
 simp_rw [mixed_sum,map_sum,mixed_blocked φ T₀,Finset.sum_add_distrib]
 simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] <;> ring
lemma partB_mixed20(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s:F):
 φ (scalarLengthTwoOperator (partB s))= -2*(∑t:F,oppVal φ t)-12*oppVal φ s+4*adjVal φ s:=by
 unfold partB
 simp_rw [mixed_sum,map_sum,mixed_alternating φ T₀,mul_add,Finset.sum_add_distrib,←Finset.mul_sum]
 simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] <;> ring
theorem twenty_A(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s r:F):
 φ (fullVertex (partA s-partA r))=12*(Fintype.card ι:ℂ)*φ (partA s-partA r)-4*(Fintype.card ι:ℂ)*φ (partB s-partB r)+8*φ (partC s-partC r)-4*φ (partE s-partE r):=by
 rw [Hsub20]
 simp only [fullVertex,map_sub,map_add,partA_comm20 φ T₀,partA_mixed20 φ T₀,adj20,opp20]
 ring
theorem twenty_B(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s r:F):
 φ (fullVertex (partB s-partB r))= -4*(Fintype.card ι:ℂ)*φ (partA s-partA r)+8*(Fintype.card ι:ℂ)*φ (partB s-partB r)+4*φ (partC s-partC r)-12*φ (partE s-partE r):=by
 rw [Hsub20]
 simp only [fullVertex,map_sub,map_add,partB_comm20 φ T₀,partB_mixed20 φ T₀,adj20,opp20]
 ring
#print axioms twenty_A
#print axioms twenty_B
end AdS5CFT4.Protected.SixSinglet
