import AdS5CFT4.Protected.SO6SingletDoubleTrace
/-! The second double-trace SO6 singlet row. Both same-flavor
and mixed-flavor cases are retained; no equal-species exclusion
is inserted by hand. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def sqComm(a b:F):P ι:=(bracket (field (ι:=ι) a) (field b)*bracket (field a) (field b)).trace

lemma grad_off(b s t:F)(hs:b≠s)(ht:b≠t):
 grad6 b (T s t:P ι)=0:=by rw [grad_pair,if_neg hs,if_neg ht,add_zero]
lemma grad_st(s t:F)(h:s≠t):
 grad6 s (T s t:P ι)=field t:=by rw [grad_pair,if_pos rfl,if_neg h,add_zero]
lemma grad_ts(s t:F)(h:s≠t):
 grad6 t (T s t:P ι)=field s:=by rw [grad_pair,if_neg h.symm,if_pos rfl,zero_add]

lemma cross_anti(a b s t:F):
 (bracket (field (ι:=ι) a) (field b)*
  (bracket (grad6 a (T s t)) (grad6 b (T s t))+
   bracket (grad6 a (T s t)) (grad6 b (T s t)))).trace=
   (if a=s∧b=t then -2*sqComm s t else 0)+
   (if a=t∧b=s then -2*sqComm s t else 0):=by
 by_cases H:s=t
 · subst t
   rw [grad_pair,grad_pair]
   by_cases U:a=s <;> by_cases V:b=s <;>
     simp [U,V,bracket,sqComm]
 by_cases U:a=s
 · subst a
   rw [grad_st _ _ H]
   by_cases V:b=t
   · subst b
     rw [grad_ts _ _ H]
     simp only [H,Ne.symm H,true_and,and_true,false_and,and_false,ite_false,ite_true,add_zero]
     simp only [sqComm,bracket,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub] <;>ring
   · by_cases W:b=s
     · subst b;rw [grad_st _ _ H];simp [H,Ne.symm H,bracket]
     · rw [grad_off _ _ _ W V];simp [H,V,W,bracket]
 · by_cases V:a=t
   · subst a
     rw [grad_ts _ _ H]
     by_cases W:b=s
     · subst b
       rw [grad_st _ _ H]
       simp only [H,Ne.symm H,true_and,and_true,false_and,and_false,ite_false,ite_true,zero_add]
       simp only [sqComm,bracket,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub] <;>ring
     · by_cases K:b=t
       · subst b;rw [grad_ts _ _ H];simp [H,Ne.symm H,bracket]
       · rw [grad_off _ _ _ W K];simp [H,W,K,bracket]
   · rw [grad_off _ _ _ U V];simp [U,V,bracket]

theorem comm_T_square(s t:F):
 commVertex (T s t*T s t:P ι)=4*sqComm s t:=by
 rw [vertex_product,comm_on_pair]
 simp only [cross_anti,Finset.sum_add_distrib,zero_mul,mul_zero,zero_add]
 have S(x y:F):(∑a:F,∑b:F,if a=x∧b=y then -2*sqComm s t else (0:P ι))=-2*sqComm s t:=by
  simp [ite_and]
 rw [S,S]
 ring

lemma cross_mixed(q b s t:F):
 (bracket (field (ι:=ι) q) (grad6 b (T s t))*bracket (field q) (grad6 b (T s t))).trace=
  (if b=s then sqComm q t else 0)+(if b=t then sqComm q s else 0)+
  (if b=s∧s=t then 2*sqComm q s else 0):=by
 by_cases H:s=t
 · subst t
   by_cases K:b=s
   · subst b
     simp only [grad_pair,ite_true,true_and,bracket,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,sqComm]
     ring
   · simp [grad_pair,K,sqComm,bracket]
 · by_cases U:b=s
   · subst b;simp [grad_st _ _ H,H,sqComm]
   · by_cases V:b=t
     · subst b;simp [grad_ts _ _ H,Ne.symm H,H,sqComm]
     · simp [grad_off _ _ _ U V,U,V,bracket]

lemma mixed_sum_b(q s t:F):
 (∑b:F,(bracket (field (ι:=ι) q) (grad6 b (T s t))*bracket (field q) (grad6 b (T s t))).trace)=
 sqComm q t+sqComm q s+(if s=t then 2*sqComm q s else 0):=by
 simp only [cross_mixed,Finset.sum_add_distrib]
 by_cases H:s=t <;>simp [H]


#print axioms comm_T_square
#print axioms mixed_sum_b
end AdS5CFT4.Protected.SixSinglet
