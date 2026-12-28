import AdS5CFT4.SUSY.CompactMixedCartanEval
/-! The actual diagonal scalar/exterior marker annihilates all
mixed creation F-term relations, including arbitrary noncommuting
preimages. It is not an assumption about a commuting quotient. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

theorem marker_Bplus{N:ℕ}(a b i j:Fin N)(v:Mix N):
    cartanMarker a b (Bplus i j v)=0:=by
  simp only [Bplus,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,map_sum,map_sub,
    marker_BC,marker_FC,mul_smul_comm]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hi:i=k <;>by_cases hj:k=j
  · subst k;subst j;exact sub_self _
  · subst k
    simp [scalarDiagonal,hj,χdiag_off a b i j hj]
  · subst j
    simp [scalarDiagonal,hi,χdiag_off a b i k hi]
  · simp [scalarDiagonal,hi,hj]

theorem marker_Fplus{N:ℕ}(a b i j:Fin N)(v:Mix N):
    cartanMarker a b (Fplus i j v)=0:=by
  simp only [Fplus,LinearMap.sum_apply,Module.End.mul_apply,map_sum,marker_FC]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hi:i=k
  · subst k
    by_cases hj:i=j
    · subst j
      rw [←mul_assoc,χdiag,ExteriorAlgebra.ι_sq_zero,zero_mul]
    · simp [χdiag_off a b i j hj]
  · simp [χdiag_off a b i k hi]

theorem actual_marker_annihilates_relations{N:ℕ}(a b:Fin N){v:Mix N}(hv:v∈relationSpan N):
    cartanMarker a b v=0:=by
  induction hv using Submodule.span_induction with
  | mem x hx=>
    rcases hx with ⟨i,j,w,hx|hx⟩
    · subst x;exact marker_Bplus a b i j w
    · subst x;exact marker_Fplus a b i j w
  | zero=>simp
  | add x y hx hy ih jh=>rw [map_add,ih,jh,add_zero]
  | smul z x hx ih=>rw [map_smul,ih,smul_zero]

lemma scalarDiagonal_sum{N:ℕ}(a b:Fin N):∑i:Fin N,scalarDiagonal a b (i,i)=0:=by
  simp [scalarDiagonal,Finset.sum_sub_distrib]

theorem marker_TB{N:ℕ}(a b:Fin N)(v:Mix N):cartanMarker a b (TB N v)=0:=by
  simp only [TB,LinearMap.sum_apply,map_sum,marker_BC,←Finset.sum_smul,scalarDiagonal_sum,zero_smul]

lemma χdiag_sum{N:ℕ}(a b:Fin N)(h:a≠b):∑i:Fin N,χdiag a b (i,i)=χmark 0+χmark 1:=by
  have H(i:Fin N):χdiag a b (i,i)=
      (if i=a then χmark 0 else 0)+(if i=b then χmark 1 else 0):=by
    by_cases ha:i=a
    · subst i;simp [χdiag_a a b h,h]
    · by_cases hb:i=b
      · subst i;simp [χdiag_b a b h,h.symm]
      · simp [χdiag_other a b i ha hb,ha,hb]
  simp [H,Finset.sum_add_distrib]

theorem marker_TF{N:ℕ}(a b:Fin N)(h:a≠b)(v:Mix N):
    cartanMarker a b (TF N v)=(χmark 0+χmark 1)*cartanMarker a b v:=by
  simp only [TF,LinearMap.sum_apply,map_sum,marker_FC,←Finset.sum_mul,χdiag_sum a b h]

#print axioms actual_marker_annihilates_relations
#print axioms marker_TB
#print axioms marker_TF
end AdS5CFT4.SUSY.CompactMixed
