import AdS5CFT4.Localization.BlackStringInvariant
/-! # Off-shell diagonal sectional expression for the genuine IIB Weyl invariant
The background value 180X⁴ may not be differentiated to compute a Wald
charge or a shear kinetic term. Reduce the actual two independent index
contractions for arbitrary diagonal curvature data *before* varying it. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization BlackStringCartan BlackR4Contraction Finset
open scoped BigOperators
variable {ι R:Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
def gram (w:ι→ι→R) (a b:ι):=∑j,w a j*w b j
private theorem diag_mid (w:ι→ι→R) (z:∀i,w i i=0) (p m q:ι):diagonal w p m m q=if p=q then -w p m else 0:=by
  by_cases e:p=q
  · subst q;by_cases h:p=m
    · subst m;simp [diagonal,z]
    · simp [diagonal,h,Ne.symm h]
  · by_cases h:p=m
    · subst m;simp [diagonal,e]
    · simp [diagonal,e,h]
theorem Aform (w:ι→ι→R) (z:∀i,w i i=0) (a b p q:ι):
    A (diagonal w) a b p q=(if p=a ∧ q=b then w a b^2 else 0)+(if a=b ∧ p=q then gram w a p else 0):=by
  rw [actualA,redA];simp_rw [diag_mid w z]
  by_cases e:a=b
  · subst b;by_cases h:p=q <;>simp [h,z,gram]
  · by_cases j:p=a
    · subst p;by_cases l:q=b
      · subst q;simp [diagonal,e,Ne.symm e,pow_two]
      · simp [diagonal,e,l,Ne.symm e,Ne.symm l]
    · simp [diagonal,e,Ne.symm e,j]
theorem Bform (w:ι→ι→R) (z:∀i,w i i=0) (sym:∀i j,w i j=w j i) (a b p q:ι):
    B (diagonal w) a b p q=(if p=a ∧ q=b then 2*w a b^2 else 0)-(if p=b ∧ q=a then 2*w a b^2 else 0):=by
  rw [actualB,redB];by_cases e:a=b
  · subst b;simp [z]
  · by_cases j:p=a ∧ q=b
    · obtain ⟨rfl,rfl⟩:=j;simp [diagonal,e,Ne.symm e];ring
    · by_cases l:p=b ∧ q=a
      · obtain ⟨rfl,rfl⟩:=l;simp [diagonal,e,Ne.symm e,sym p q];ring
      · simp [diagonal,j,l]
private theorem evalA (w:ι→ι→R) (z:∀i,w i i=0) (a b:ι) (T:ι→ι→R):
    (∑p,∑q,A (diagonal w) a b p q*T p q)=w a b^2*T a b+(if a=b then ∑p,gram w a p*T p p else 0):=by
  simp_rw [Aform w z a b];by_cases e:a=b <;>simp [e,ite_and,ite_mul,add_mul,sum_add_distrib,Finset.sum_ite_irrel]
private theorem evalB (w:ι→ι→R) (z:∀i,w i i=0) (sym:∀i j,w i j=w j i) (a b:ι) (T:ι→ι→R):
    (∑p,∑q,B (diagonal w) a b p q*T p q)=2*w a b^2*T a b-2*w a b^2*T b a:=by
  simp_rw [Bform w z sym a b];simp [ite_and,ite_mul,sub_mul,sum_sub_distrib,Finset.sum_ite_irrel]
private theorem fixA (w:ι→ι→R) (z:∀i,w i i=0) (a b:ι):
    (∑p,∑q,A (diagonal w) a b p q*A (diagonal w) a p q b)=
      w a b^2*gram w a b+(if a=b then (gram w a a)^2 else 0):=by
  rw [evalA w z a b (fun p q=>A (diagonal w) a p q b)]
  have h:A (diagonal w) a a b b=gram w a b:=by by_cases e:b=a <;>simp [Aform,z,e]
  rw [h];by_cases e:a=b
  · subst b;have l (p:ι):A (diagonal w) a p p a=if p=a then gram w a a else 0:=by by_cases p0:p=a <;>simp [Aform,z,p0,eq_comm]
    simp [l,mul_ite,pow_two]
  · simp [e]
private theorem fixB (w:ι→ι→R) (z:∀i,w i i=0) (sym:∀i j,w i j=w j i) (a b:ι):
    (∑p,∑q,B (diagonal w) a b p q*A (diagonal w) a p q b)=2*w a b^2*gram w a b-2*w a b^4:=by
  rw [evalB w z sym a b (fun p q=>A (diagonal w) a p q b)]
  by_cases e:a=b
  · subst b;simp [z]
  · simp [Aform,z,e,Ne.symm e];ring
def diagInvariant (w:ι→ι→R):=(∑i,(gram w i i)^2)+∑i,∑j,(2*w i j^2*gram w i j-w i j^4)
theorem offshell (w:ι→ι→R) (z:∀i,w i i=0) (sym:∀i j,w i j=w j i):
    twiceW (diagonal w)=2*diagInvariant w:=by
  unfold twiceW first second;simp_rw [fixA w z,fixB w z sym];unfold diagInvariant
  simp only [sum_add_distrib,sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [mul_assoc,←mul_sum];ring
#print axioms offshell
end AdS5CFT4.Gauge.IIBShear
