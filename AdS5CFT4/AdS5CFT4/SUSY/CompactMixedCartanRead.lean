import AdS5CFT4.SUSY.CompactMixedCartanRelations
import AdS5CFT4.SUSY.CompactMixedCartanTrace
/-! A diagonal commuting scalar marker with two genuine independent
odd directions detects the degree-five product of two odd traces.
The trace center is subtracted before reading each constituent. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

lemma marker_cartBC{N:ℕ}(a b i j:Fin N)(v:Mix N):
    cartanMarker a b (cartBC i j v)=scalarDiagonal a b (i,j) • cartanMarker a b v:=by
  unfold cartBC
  rw [LinearMap.sub_apply,map_sub,marker_BC]
  by_cases E:i=j <;>simp [E,LinearMap.smul_apply,map_smul,marker_TB]
lemma marker_cartFC_diag{N:ℕ}(a b i:Fin N)(h:a≠b)(v:Mix N):
    cartanMarker a b (cartFC i i v)=
    (χdiag a b (i,i)-(N:ℂ)⁻¹ • (χmark 0+χmark 1))*cartanMarker a b v:=by
  unfold cartFC
  simp only [ite_true,LinearMap.sub_apply,map_sub,LinearMap.smul_apply,map_smul,marker_FC,marker_TF a b h,sub_mul,smul_mul_assoc]

lemma scalarDiagonal_off{N:ℕ}(a b i j:Fin N)(h:i≠j):scalarDiagonal a b (i,j)=0:=by
  simp [scalarDiagonal,h]
lemma marker_matProduct_cartBC{N:ℕ}(a b i j:Fin N)(A:Fin N→Fin N→Op N)(v:Mix N):
    cartanMarker a b (matProduct cartBC A i j v)=
    scalarDiagonal a b (i,i) • cartanMarker a b (A i j v):=by
  unfold matProduct
  simp only [LinearMap.sum_apply,Module.End.mul_apply,map_sum,marker_cartBC]
  rw [Finset.sum_eq_single i]
  · intro k hk H;rw [scalarDiagonal_off a b i k H.symm,zero_smul]
  · simp

lemma marker_trace1_sum{N:ℕ}(a b:Fin N)(h:a≠b)(v:Mix N):
    cartanMarker a b (oddTrace1 N v)=
    (∑i:Fin N,scalarDiagonal a b (i,i) • (χdiag a b (i,i)-
      (N:ℂ)⁻¹ • (χmark 0+χmark 1)))*cartanMarker a b v:=by
  simp only [oddTrace1,opTrace,LinearMap.sum_apply,map_sum,marker_matProduct_cartBC,marker_cartFC_diag a b _ h,Finset.sum_mul,smul_mul_assoc]
lemma marker_trace2_sum{N:ℕ}(a b:Fin N)(h:a≠b)(v:Mix N):
    cartanMarker a b (oddTrace2 N v)=
    (∑i:Fin N,(scalarDiagonal a b (i,i))^2 • (χdiag a b (i,i)-
      (N:ℂ)⁻¹ • (χmark 0+χmark 1)))*cartanMarker a b v:=by
  simp only [oddTrace2,opTrace,LinearMap.sum_apply,map_sum,marker_matProduct_cartBC,marker_cartFC_diag a b _ h,Finset.sum_mul,smul_mul_assoc,smul_smul,pow_two]

lemma diag_scalar_a{N:ℕ}(a b:Fin N)(h:a≠b):scalarDiagonal a b (a,a)=1:=by simp [scalarDiagonal,h]
lemma diag_scalar_b{N:ℕ}(a b:Fin N)(h:a≠b):scalarDiagonal a b (b,b)= -1:=by simp [scalarDiagonal,h.symm]
lemma diag_scalar_other{N:ℕ}(a b i:Fin N)(ha:i≠a)(hb:i≠b):scalarDiagonal a b (i,i)=0:=by simp [scalarDiagonal,ha,hb]
lemma sparse_two_sum{N:ℕ}(a b:Fin N)(h:a≠b)(f:Fin N→CartanOdd)
    (H:∀i,i≠a→i≠b→f i=0):∑i:Fin N,f i=f a+f b:=by
  have E(i:Fin N):f i=(if i=a then f a else 0)+(if i=b then f b else 0):=by
    by_cases A:i=a
    · subst i;simp [h]
    · by_cases B:i=b
      · subst i;simp [h.symm]
      · simp [A,B,H i A B]
  calc
    _=(∑i:Fin N,((if i=a then f a else 0)+(if i=b then f b else 0))):=Finset.sum_congr rfl fun i _=>E i
    _=_:=by simp [Finset.sum_add_distrib]

theorem marker_trace1{N:ℕ}(a b:Fin N)(h:a≠b)(v:Mix N):
    cartanMarker a b (oddTrace1 N v)=(χmark 0-χmark 1)*cartanMarker a b v:=by
  rw [marker_trace1_sum a b h]
  rw [sparse_two_sum a b h _ (fun i ha hb=>by rw [diag_scalar_other a b i ha hb,zero_smul])]
  rw [diag_scalar_a a b h,diag_scalar_b a b h,χdiag_a a b h,χdiag_b a b h]
  simp only [one_smul,neg_smul]
  congr 1
  abel
theorem marker_trace2{N:ℕ}(a b:Fin N)(h:a≠b)(v:Mix N):
    cartanMarker a b (oddTrace2 N v)=
    ((1-2*(N:ℂ)⁻¹) • (χmark 0+χmark 1))*cartanMarker a b v:=by
  rw [marker_trace2_sum a b h]
  rw [sparse_two_sum a b h _ (fun i ha hb=>by rw [diag_scalar_other a b i ha hb,zero_pow (by decide),zero_smul])]
  rw [diag_scalar_a a b h,diag_scalar_b a b h,χdiag_a a b h,χdiag_b a b h]
  norm_num
  congr 1
  module
lemma χmark_sq(i:Fin 2):χmark i*χmark i=0:=ExteriorAlgebra.ι_sq_zero _
lemma χmark_swap:χmark 1*χmark 0= -(χmark 0*χmark 1):=by
  apply eq_neg_of_add_eq_zero_left
  exact ExteriorAlgebra.ι_add_mul_swap _ _

theorem actual_oddTraceProduct_marker{N:ℕ}(a b:Fin N)(h:a≠b):
    cartanMarker a b (oddTraceProduct N)=
      (2*(1-2*(N:ℂ)⁻¹)) • (χmark 0*χmark 1):=by
  rw [oddTraceProduct,marker_trace1 a b h,marker_trace2 a b h,marker_vac,mul_one,mul_smul_comm,
    sub_mul,mul_add,mul_add,χmark_sq,χmark_sq,χmark_swap]
  module

#print axioms marker_trace1
#print axioms marker_trace2
#print axioms actual_oddTraceProduct_marker
end AdS5CFT4.SUSY.CompactMixed
