import AdS5CFT4.Protected.SO6SingletCommSingleRows
import AdS5CFT4.Protected.SO6SingletMixedSingleRows
/-! Complete the finite-N four-state real SO6 scalar singlet block
of the original one-loop vertex. Rows are derived before comparison
to BKS hep-th/0303060 Eq.(1.10); no source coefficients are input. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma comm_sum6 {α:Type*}(s:Finset α)(f:α→P ι):
 commVertex (∑i∈s,f i)=∑i∈s,commVertex (f i):=by
 induction s using Finset.induction with
 | empty=>
   have H(a b:F):dComm a b (0:P ι)=0:=by
     ext i j;simp [dComm,antisymDerivative,pcolor]
   simp [commVertex,H]
 | insert a s H ih=>simp [H,comm_add,ih]

lemma adj_sum(φ:P ι→+*ℂ):
 (∑u:F,adjVal φ u)=φ C2+(Fintype.card ι:ℂ)*φ A:=by
 unfold adjVal C2 K A
 simp only [map_mul,map_sum,Finset.sum_add_distrib,←Finset.mul_sum]
 simp_rw [←Finset.sum_mul]
 rw [←Finset.mul_sum,Finset.sum_comm (s:=univ) (t:=univ)]

lemma opp_sum(φ:P ι→+*ℂ):(∑u:F,oppVal φ u)=φ E2:=by
 unfold oppVal E2
 simp only [map_sum,map_mul,pow_two]
 rw [Finset.sum_comm]

lemma sum_left6(f:F→ℂ):(∑s:F,∑t:F,f s)=6*∑s:F,f s:=by
 simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
lemma sum_right6(f:F→ℂ):(∑s:F,∑t:F,f t)=6*∑t:F,f t:=by
 simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
lemma sum_diag6(f:F→ℂ):(∑s:F,∑t:F,if s=t then f s else 0)=∑s:F,f s:=by simp

theorem blocked_row(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0):
 φ (fullVertex A)=18*(Fintype.card ι:ℂ)*φ A-4*(Fintype.card ι:ℂ)*φ B+
 14*φ C2-4*φ E2:=by
 have H:φ (commVertex A)=4*(Fintype.card ι:ℂ)*(φ A-φ B):=by
   unfold A B
   simp_rw [comm_sum6,map_sum,comm_blocked φ T₀,map_sub,←Finset.mul_sum,Finset.sum_sub_distrib]
 have J:φ (scalarLengthTwoOperator A)=14*(φ C2+(Fintype.card ι:ℂ)*φ A)-4*φ E2:=by
   conv_lhs=>unfold A
   simp_rw [mixed_sum,map_sum,mixed_blocked φ T₀,Finset.sum_add_distrib,
     sum_right6,sum_left6,sum_diag6,Finset.sum_sub_distrib,←Finset.mul_sum,adj_sum,opp_sum]
   ring
 rw [fullVertex,map_add,H,J];ring

theorem alternating_row(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0):
 φ (fullVertex B)= -4*(Fintype.card ι:ℂ)*φ A+8*(Fintype.card ι:ℂ)*φ B+
 4*φ C2-24*φ E2:=by
 have H:φ (commVertex B)=8*(Fintype.card ι:ℂ)*(φ B-φ A):=by
   unfold A B
   simp_rw [comm_sum6,map_sum,comm_alternating φ T₀,map_sub,←Finset.mul_sum,Finset.sum_sub_distrib]
 have J:φ (scalarLengthTwoOperator B)=4*(φ C2+(Fintype.card ι:ℂ)*φ A)-24*φ E2:=by
   conv_lhs=>unfold B
   simp_rw [mixed_sum,map_sum,mixed_alternating φ T₀,mul_add,Finset.sum_add_distrib,
     sum_right6,sum_left6,sum_diag6,←Finset.mul_sum,adj_sum,opp_sum]
   ring
 rw [fullVertex,map_add,H,J];ring

theorem actual_four_rows(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0):
 φ (fullVertex A)=18*(Fintype.card ι:ℂ)*φ A-4*(Fintype.card ι:ℂ)*φ B+
 14*φ C2-4*φ E2 ∧
 φ (fullVertex B)= -4*(Fintype.card ι:ℂ)*φ A+8*(Fintype.card ι:ℂ)*φ B+
 4*φ C2-24*φ E2 ∧
 φ (fullVertex C2)=24*(Fintype.card ι:ℂ)*φ C2+24*φ (A-B) ∧
 φ (fullVertex E2)=4*(Fintype.card ι:ℂ)*φ C2+20*φ (A-B):=
 ⟨blocked_row φ T₀,alternating_row φ T₀,K_squared_join φ T₀,E_squared_join φ T₀⟩

#print axioms blocked_row
#print axioms alternating_row
#print axioms actual_four_rows
end AdS5CFT4.Protected.SixSinglet
