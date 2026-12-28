import AdS5CFT4.Protected.SO6SingletSecondDouble
/-! Actual second double-trace row in original BKS normalization.
No single-trace eigenvectors or spectral assumptions enter. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma comm_add(f g:P ι):commVertex (f+g)=commVertex f+commVertex g:=by
 have H(a b:F):dComm a b (f+g)=dComm a b f+dComm a b g:=by
  apply Matrix.ext
  intro i j
  simp only [dComm,antisymDerivative,pcolor,map_add,Matrix.add_apply,←Finset.sum_add_distrib]
  apply sum_congr rfl;intro k _;ring
 simp only [commVertex,H,mul_add,Matrix.trace_add,Finset.sum_add_distrib,neg_add]

lemma full_add(f g:P ι):fullVertex (f+g)=fullVertex f+fullVertex g:=by
 simp only [fullVertex,comm_add,mixed_add]
 ring
lemma full_sum {α:Type*}(s:Finset α)(f:α→P ι):
 fullVertex (∑i∈s,f i)=∑i∈s,fullVertex (f i):=by
 induction s using Finset.induction with
 | empty=>
   have H(a b:F):dComm a b (0:P ι)=0:=by
     apply Matrix.ext
     intro i j
     simp [dComm,antisymDerivative,pcolor]
   simp [fullVertex,commVertex,H,scalarLengthTwoOperator,mixedNormal]
 | insert a s H ih=>simp [H,full_add,ih]

lemma sum_mixed_cross:
 (∑s:F,∑t:F,∑q:F,∑b:F,
  (bracket (field (ι:=ι) q) (grad6 b (T s t))*bracket (field q) (grad6 b (T s t))).trace)=
 14*(∑q:F,∑s:F,sqComm q s:P ι):=by
 simp_rw [mixed_sum_b]
 simp only [Finset.sum_add_distrib]
 have H1:(∑s:F,∑t:F,∑q:F,sqComm q t:P ι)=6*(∑q:F,∑s:F,sqComm q s):=by
  rw [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_comm]
  norm_num
 have H2:(∑s:F,∑t:F,∑q:F,sqComm q s:P ι)=6*(∑q:F,∑s:F,sqComm q s):=by
  simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  rw [Finset.sum_comm]
  norm_num
 have H3:(∑s:F,∑t:F,∑q:F,if s=t then 2*sqComm q s else (0:P ι))=2*(∑q:F,∑s:F,sqComm q s):=by
  have H(s:F):(∑t:F,∑q:F, if s=t then 2*sqComm q s else (0:P ι))=2*∑q:F,sqComm q s:=by
   rw [Finset.sum_comm]
   simp [←Finset.mul_sum]
  simp_rw [H]
  rw [←Finset.mul_sum,Finset.sum_comm]
 rw [H1,H2,H3]
 ring

lemma pair_mixed_eval(φ:P ι→+*ℂ)(tracefree:∀s:F,φ (field s).trace=0)(s t:F):
 φ (scalarLengthTwoOperator (T s t))=if s=t then 2*(Fintype.card ι:ℂ)*φ K else 0:=by
 rw [T,scalar_length_two]
 by_cases H:s=t
 · rw [if_pos H,if_pos H]
   simp only [map_mul,map_ofNat,map_sum,map_sub,map_natCast,map_pow,tracefree,zero_pow (by decide:2≠0),sub_zero,←Finset.mul_sum]
   simp only [K,T,map_sum]
   ring
 · simp [H]

theorem E_squared_join(φ:P ι→+*ℂ)(tracefree:∀s:F,φ (field s).trace=0):
 φ (fullVertex E2)=4*(Fintype.card ι:ℂ)*φ C2+20*φ (A-B):=by
 have L(s t:F):φ (fullVertex (T s t*T s t))=
   4*φ (sqComm s t)+2*(φ (T s t)*(if s=t then 2*(Fintype.card ι:ℂ)*φ K else 0))-
   φ (∑q:F,∑b:F,(bracket (field (ι:=ι) q) (grad6 b (T s t))*bracket (field q) (grad6 b (T s t))).trace):=by
    simp only [fullVertex,comm_T_square,mixed_vertex_product,map_add,map_sub,map_mul,map_ofNat,pair_mixed_eval φ tracefree]
    ring
 simp only [E2,full_sum,map_sum]
 simp_rw [L]
 -- The exact diagonal contributions select only s=t; the cross is the
 -- physical original mixed vertex already measured in sum_mixed_cross.
 have S:(∑s:F,∑t:F,φ (T s t)*(if s=t then 2*(Fintype.card ι:ℂ)*φ K else 0))=
   2*(Fintype.card ι:ℂ)*φ C2:=by
  simp_rw [mul_ite,mul_zero]
  simp only [sum_ite_eq,mem_univ,ite_true,←Finset.sum_mul,←map_sum]
  unfold C2 K
  rw [map_mul]
  ring
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
 -- return measured color contractions to their polynomial sums.
 rw [S]
 simp_rw [←map_sum]
 change _=_
 rw [show (∑s:F,∑t:F,sqComm s t:P ι)=2*(B-A) from comm_trace_sum]
 rw [sum_mixed_cross]
 simp only [show (∑q:F,∑s:F,sqComm q s:P ι)=2*(B-A) from comm_trace_sum,map_mul,map_ofNat,map_sub]
 ring

#print axioms sum_mixed_cross
#print axioms E_squared_join
end AdS5CFT4.Protected.SixSinglet
