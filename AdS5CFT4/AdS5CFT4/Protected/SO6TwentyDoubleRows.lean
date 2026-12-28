import AdS5CFT4.Protected.SO6TwentySingleRows
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def partSq(s:F):P ι:=∑t:F,sqComm s t
lemma sq20sym(s t:F):(sqComm s t:P ι)=sqComm t s:=by
 unfold sqComm
 rw [comm_trace_pair,comm_trace_pair,blocked_symm s t,alternating_symm s t]
lemma sq20part(s:F):(partSq s:P ι)=2*(partB s-partA s):=by
 unfold partSq partB partA
 simp only [sqComm,comm_trace_pair,mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum]
lemma Ccomm20(a b s:F):
 (bracket (field (ι:=ι) a) (field b)*(bracket (grad6 a (T s s)) (grad6 b K)+bracket (grad6 a K) (grad6 b (T s s)))).trace=
 (if a=s then 4*sqComm s b else 0)+(if b=s then 4*sqComm a s else 0):=by
 rw [grad_pair,grad_pair,grad_K,grad_K]
 by_cases A:a=s <;> by_cases B:b=s
 · subst a;subst b;simp [sqComm,bracket]
 · subst a;simp only [A,B,ite_true,ite_false,zero_add,add_zero,bracket,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,sqComm,mul_zero,zero_mul,Matrix.trace_zero];ring
 · subst b;simp only [A,B,ite_true,ite_false,zero_add,add_zero,bracket,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,sqComm,mul_zero,zero_mul,Matrix.trace_zero];ring
 · simp [A,B,bracket]
lemma Cmix20(q b s:F):
 (bracket (field (ι:=ι) q) (grad6 b (T s s))*bracket (field q) (grad6 b K)).trace=(if b=s then 4*sqComm q s else 0):=by
 rw [grad_pair,grad_K]
 by_cases H:b=s
 · subst b;simp only [ite_true,bracket,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,sqComm,mul_zero,zero_mul,Matrix.trace_zero];ring
 · simp [H,bracket]
lemma CcommSum20(s:F):commVertex (partC s:P ι) = -8*partSq s:=by
 rw [partC,vertex_product,comm_on_pair,comm_on_K]
 simp only [mul_zero,zero_add,zero_sub,Ccomm20,Finset.sum_add_distrib]
 have L:(∑a:F,∑b:F,if a=s then 4*sqComm s b else (0:P ι))=4*partSq s:=by
   rw [Finset.sum_comm];simp [partSq,←Finset.mul_sum]
 have R:(∑a:F,∑b:F,if b=s then 4*sqComm a s else (0:P ι))=4*partSq s:=by
   simp only [sum_ite_eq',sum_ite_eq,mem_univ,ite_true]
   simp_rw [show ∀a:F,(sqComm a s:P ι)=sqComm s a from fun a=>sq20sym a s,←Finset.mul_sum,partSq]
 rw [L,R];ring
lemma CmixSum20(s:F):
 (∑q:F,∑b:F,(bracket (field (ι:=ι) q) (grad6 b (T s s))*bracket (field q) (grad6 b K)).trace)=4*partSq s:=by
 simp only [Cmix20,sum_ite_eq',sum_ite_eq,mem_univ,ite_true]
 simp_rw [show ∀q:F,(sqComm q s:P ι)=sqComm s q from fun q=>sq20sym q s,←Finset.mul_sum,partSq]
lemma partC_full20(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s:F):
 φ (fullVertex (partC s))=12*(Fintype.card ι:ℂ)*φ (partC s)+24*(φ (partA s)-φ (partB s))+2*(Fintype.card ι:ℂ)*φ K^2:=by
 have HK:φ (scalarLengthTwoOperator (K:P ι))=12*(Fintype.card ι:ℂ)*φ K:=by
   simpa only [K,T,mixed_sum] using konishi_actual_finite_color φ T₀
 rw [fullVertex,CcommSum20,partC,mixed_vertex_product,CmixSum20,sq20part]
 simp only [map_add,map_sub,map_mul,map_neg,map_ofNat,pair_mixed_eval φ T₀,ite_true,HK,partC]
 ring
lemma Eatom20(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t:F):
 φ (fullVertex (T s t*T s t))=4*φ (sqComm s t)+
 2*(φ (T s t)*(if s=t then 2*(Fintype.card ι:ℂ)*φ K else 0))-
 φ (∑q:F,(sqComm q t+sqComm q s+(if s=t then 2*sqComm q s else 0))) :=by
 simp only [fullVertex,comm_T_square,mixed_vertex_product,map_add,map_sub,map_mul,map_ofNat,pair_mixed_eval φ T₀,mixed_sum_b]
 ring
lemma Ejoin20(s:F):
 (∑t:F,∑q:F,(sqComm q t+sqComm q s+(if s=t then 2*sqComm q s else 0):P ι))=
 (∑t:F,∑q:F,sqComm q t:P ι)+8*partSq s:=by
 simp only [Finset.sum_add_distrib]
 have L:(∑t:F,∑q:F,sqComm q s:P ι)=6*partSq s:=by
   simp_rw [show ∀q:F,(sqComm q s:P ι)=sqComm s q from fun q=>sq20sym q s]
   simp [partSq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 have R:(∑t:F,∑q:F,if s=t then 2*sqComm q s else (0:P ι))=2*partSq s:=by
   rw [Finset.sum_comm]
   simp_rw [show ∀q:F,(sqComm q s:P ι)=sqComm s q from fun q=>sq20sym q s]
   simp [partSq,←Finset.mul_sum]
 rw [L,R];ring
lemma partE_full20(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s:F):
 φ (fullVertex (partE s))=4*(Fintype.card ι:ℂ)*φ (partC s)+8*(φ (partA s)-φ (partB s))-
 φ (∑t:F,∑q:F,sqComm q t:P ι):=by
 unfold partE
 simp_rw [full_sum,map_sum,Eatom20 φ T₀]
 have S:(∑t:F,φ (T s t)*(if s=t then 2*(Fintype.card ι:ℂ)*φ K else 0))=2*(Fintype.card ι:ℂ)*φ (partC s):=by
   simp_rw [mul_ite,mul_zero]
   simp [partC] <;> ring
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
 rw [S]
 simp_rw [←map_sum]
 have W:=Ejoin20 (ι:=ι) s
 simp only [Finset.sum_add_distrib] at W
 simp only [Finset.sum_add_distrib]
 rw [W,show (∑t:F,sqComm s t:P ι)=partSq s from rfl,sq20part]
 simp only [map_add,map_sub,map_mul,map_ofNat];ring
theorem twenty_C(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s r:F):
 φ (fullVertex (partC s-partC r))=12*(Fintype.card ι:ℂ)*φ (partC s-partC r)+24*(φ (partA s-partA r)-φ (partB s-partB r)):=by
 rw [Hsub20]
 simp only [map_sub,partC_full20 φ T₀]
 ring
theorem twenty_E(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s r:F):
 φ (fullVertex (partE s-partE r))=4*(Fintype.card ι:ℂ)*φ (partC s-partC r)+8*(φ (partA s-partA r)-φ (partB s-partB r)):=by
 rw [Hsub20]
 simp only [map_sub,partE_full20 φ T₀]
 ring
#print axioms twenty_C
#print axioms twenty_E
end AdS5CFT4.Protected.SixSinglet
