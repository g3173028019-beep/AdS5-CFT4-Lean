import AdS5CFT4.Protected.ShapeTensorRicci
/-! Remaining original Einstein rows of a purely internal TT
metric perturbation on the actual block-diagonal product. The
ordinary product connection preserves tensor index types;
cross-factor curvature vanishes. These are explicitly recorded
second-jet compatibility conditions, not an assumption that the
off-diagonal Einstein rows vanish. The ordered five-form is the
actual electric and magnetic volume form support. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor.Product
open Finset RR Ricci
open scoped BigOperators
abbrev IX:=I⊕I
abbrev J:=IX→IX→IX→IX→ℂ
def eta:IX→ℂ
 | .inl a=>if a=0 then -1 else 1
 | .inr _=>1
def connDerivative(B:J)(a k i j:IX):ℂ:=(B a i k j+B a j k i-B a k i j)/2
def ricci(B:J)(i j:IX):ℂ:=∑a:IX,eta a*(connDerivative B a a i j-connDerivative B j a i a)
def tensorTrace(B:J)(i j:IX):ℂ:=∑a:I,B i j (.inr a) (.inr a)
def internalDivergence(B:J)(i j:IX):ℂ:=∑a:I,B i (.inr a) (.inr a) j
structure InternalJet (B:J):Prop where
 sym:∀ a b c d,B a b c d=B a b d c
 noExternal:∀a b i j, B a b (.inl i) j=0
 trace:∀i j,tensorTrace B i j=0
 divergence:∀i j,internalDivergence B i j=0
 commute:∀a b c d,B (.inr a) (.inl b) c d=B (.inl b) (.inr a) c d
lemma external_right{B:J}(H:InternalJet B)(a b i j):B a b i (.inl j)=0:=by rw [H.sym,H.noExternal]
lemma ricci_expansion{B:J}(H:InternalJet B)(i j:IX):
 ricci B i j=(∑a:IX,eta a*(B a i a j+B a j a i-B a a i j-B j i a a))/2:=by
 unfold ricci connDerivative
 have E(a:IX):eta a*((B a i a j+B a j a i-B a a i j)/2-
    (B j i a a+B j a a i-B j a i a)/2)=
    eta a*(B a i a j+B a j a i-B a a i j-B j i a a)/2:=by
   rw [H.sym j a a i];ring
 simp_rw [E,←sum_div]
theorem original_external_row{B:J}(H:InternalJet B)(i j:I):
 ricci B (.inl i) (.inl j)=0:=by
 rw [ricci_expansion H,Fintype.sum_sum_type]
 simp_rw [H.noExternal,external_right H,zero_add,sub_zero,zero_sub,eta,mul_zero,Finset.sum_const_zero,one_mul,zero_add,Finset.sum_neg_distrib]
 rw [show (∑a:I,B (.inl j) (.inl i) (.inr a) (.inr a))=tensorTrace B (.inl j) (.inl i) from rfl,H.trace,neg_zero,zero_div]
theorem original_mixed_row{B:J}(H:InternalJet B)(i j:I):
 ricci B (.inl i) (.inr j)=0 :=by
 rw [ricci_expansion H,Fintype.sum_sum_type]
 simp_rw [H.noExternal,external_right H,zero_add,add_zero,sub_zero,eta,mul_zero,Finset.sum_const_zero,one_mul,zero_add,Finset.sum_sub_distrib,H.commute]
 rw [show (∑a:I,B (.inl i) (.inr a) (.inr a) (.inr j))=internalDivergence B (.inl i) (.inr j) from rfl,H.divergence,
   show (∑a:I,B (.inl i) (.inr j) (.inr a) (.inr a))=tensorTrace B (.inl i) (.inr j) from rfl,H.trace,sub_zero,zero_div]
theorem original_mixed_transpose{B:J}(H:InternalJet B)(i j:I):
 ricci B (.inr j) (.inl i)=0 :=by
 rw [ricci_expansion H,Fintype.sum_sum_type]
 simp only [H.noExternal,external_right H,zero_add,add_zero,sub_zero,eta,mul_zero,Finset.sum_const_zero,one_mul,zero_add,Finset.sum_sub_distrib,H.commute]
 rw [show (∑a:I,B (.inl i) (.inr a) (.inr a) (.inr j))=internalDivergence B (.inl i) (.inr j) from rfl,H.divergence,
   show (∑a:I,B (.inl i) (.inr j) (.inr a) (.inr a))=tensorTrace B (.inl i) (.inr j) from rfl,H.trace,sub_zero,zero_div]
def five(f:ℂ):IX→IX→IX→IX→IX→ℂ
 | .inl a,.inl b,.inl c,.inl d,.inl e=> -f*(eps a b c d e:ℂ)
 | .inr a,.inr b,.inr c,.inr d,.inr e=> f*(eps a b c d e:ℂ)
 | _,_,_,_,_=>0
def rrLinear(f:ℂ)(h:H)(a b:IX):ℂ:=
 (∑k:I,∑l:I,h k l*(∑i:IX,∑j:IX,∑m:IX,eta i*eta j*eta m*five f a (.inr k) i j m*five f b (.inr l) i j m))/24
theorem rr_external_left(f:ℂ)(h:H)(a:I)(b:IX):rrLinear f h (.inl a) b=0:=by
 have E(k:I)(i j m:IX):five f (.inl a) (.inr k) i j m=0:=by cases i <;>cases j <;>cases m <;>rfl
 unfold rrLinear;simp [E]
theorem rr_external_right(f:ℂ)(h:H)(a:IX)(b:I):rrLinear f h a (.inl b)=0:=by
 have E(k:I)(i j m:IX):five f (.inl b) (.inr k) i j m=0:=by cases i <;>cases j <;>cases m <;>rfl
 unfold rrLinear;simp [E]
theorem true_other_Einstein_rows{B:J}(H:InternalJet B)(L:ℝ)(h:RR.H)(i j:I):
 ricci B (.inl i) (.inl j)+rrLinear (4/(L:ℂ)) h (.inl i) (.inl j)=0 ∧
 ricci B (.inl i) (.inr j)+rrLinear (4/(L:ℂ)) h (.inl i) (.inr j)=0 ∧
 ricci B (.inr j) (.inl i)+rrLinear (4/(L:ℂ)) h (.inr j) (.inl i)=0:=by
 simp [original_external_row H,original_mixed_row H,original_mixed_transpose H,rr_external_left,rr_external_right]
end AdS5CFT4.Protected.ShapeTensor.Product
#print axioms AdS5CFT4.Protected.ShapeTensor.Product.true_other_Einstein_rows
