import AdS5CFT4.Moduli.CircleKKKoszul
/-! General Ricci contractions for the same normal-frame circle
lift. The base-connection first derivative is retained as arbitrary
DΓ (giving the true base Ricci), while DF is the actual curvature
first jet. Constant radius, invariant circle and orthonormal base
frame are the assumptions; no field equation is presumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.CircleKK
open Finset
open scoped BigOperators
variable {ι:Type*}[Fintype ι]

def derivativeGamma(η:ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ):
    Lift ι→Lift ι→Lift ι→Lift ι→ℝ
  | .inl a,.inl b,.inl c,.inl d=>DΓ a b c d
  | .inl a,b,c,d=>gamma η (DF a) b c d
  | .inr _,_,_,_=>0
def curvature(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)(i j k l:Lift ι):ℝ:=
  derivativeGamma η DΓ DF i j k l-derivativeGamma η DΓ DF j i k l+
  ∑a:Lift ι,(gamma η F j k a*gamma η F i a l-gamma η F i k a*gamma η F j a l-
    bracket F i j a*gamma η F a k l)
def ricci(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)(a b:Lift ι):ℝ:=
  ∑i:Lift ι,curvature η F DΓ DF i a b i
def baseRicci(DΓ:ι→ι→ι→ι→ℝ)(a b:ι):ℝ:=∑i:ι,(DΓ i a b i-DΓ a i b i)

lemma anti_diag(F:ι→ι→ℝ)(h:∀a b,F a b= -F b a)(i:ι):F i i=0:=by have e:=h i i;linarith

private theorem horizontal_curv_row(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)
    (anti:∀a b,F a b= -F b a)(i a b:ι):
    curvature η F DΓ DF (.inl i) (.inl a) (.inl b) (.inl i)=
      DΓ i a b i-DΓ a i b i-3/4*η i*F a i*F b i:=by
  unfold curvature
  rw [Fintype.sum_sum_type]
  simp [gamma,derivativeGamma,bracket,anti_diag F anti]
  rw [anti i a,anti i b]
  ring
private theorem vertical_curv_row(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)(a b:ι):
    curvature η F DΓ DF (.inr ()) (.inl a) (.inl b) (.inr ())=
      ∑i:ι,η i*F a i*F b i/4:=by
  unfold curvature
  rw [Fintype.sum_sum_type]
  simp [gamma,derivativeGamma,bracket]
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring
theorem ricci_horizontal(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)
    (anti:∀a b,F a b= -F b a)(a b:ι):
    ricci η F DΓ DF (.inl a) (.inl b)=
      baseRicci DΓ a b-(1/2)*∑i:ι,η i*F a i*F b i:=by
  unfold ricci baseRicci
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  change (∑i:ι,curvature η F DΓ DF (.inl i) (.inl a) (.inl b) (.inl i))+
      curvature η F DΓ DF (.inr ()) (.inl a) (.inl b) (.inr ())=
      (∑i:ι,(DΓ i a b i-DΓ a i b i))-(1/2)*∑i:ι,η i*F a i*F b i
  rw [vertical_curv_row]
  simp_rw [horizontal_curv_row η F DΓ DF anti]
  have e:(∑i:ι,3/4*η i*F a i*F b i)=(3/4)*(∑i:ι,η i*F a i*F b i):=by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  have f:(∑i:ι,η i*F a i*F b i/4)=(1/4)*(∑i:ι,η i*F a i*F b i):=by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [sum_sub_distrib,e,f]
  ring

private theorem vertical_vert_row(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)
    (anti:∀a b,F a b= -F b a)(i:ι):
    curvature η F DΓ DF (.inl i) (.inr ()) (.inr ()) (.inl i)=
      ∑j:ι,η i*η j*(F i j)^2/4:=by
  unfold curvature
  rw [Fintype.sum_sum_type]
  simp [gamma,derivativeGamma,bracket]
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [anti j i]
  ring
theorem ricci_vertical(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)
    (anti:∀a b,F a b= -F b a):
    ricci η F DΓ DF (.inr ()) (.inr ())=(1/4)*∑i:ι,∑j:ι,η i*η j*(F i j)^2:=by
  unfold ricci
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  simp_rw [vertical_vert_row η F DΓ DF anti]
  have e:curvature η F DΓ DF (.inr ()) (.inr ()) (.inr ()) (.inr ())=0:=by
    simp [curvature,gamma,derivativeGamma,bracket]
  rw [e,add_zero]
  simp_rw [div_eq_mul_inv,←sum_mul]
  ring

theorem ricci_mixed_forward(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)
    (antiD:∀k a b,DF k a b= -DF k b a)(a:ι):
    ricci η F DΓ DF (.inl a) (.inr ())=(1/2)*∑i:ι,η i*DF i a i:=by
  unfold ricci curvature
  simp only [Fintype.sum_sum_type,Fintype.sum_unique]
  simp [gamma,derivativeGamma,bracket,anti_diag _ (antiD a)]
  simp_rw [div_eq_mul_inv,←sum_mul]
  ring
theorem ricci_mixed_reverse(η:ι→ℝ)(F:ι→ι→ℝ)(DΓ:ι→ι→ι→ι→ℝ)(DF:ι→ι→ι→ℝ)(a:ι):
    ricci η F DΓ DF (.inr ()) (.inl a)=(1/2)*∑i:ι,η i*DF i a i:=by
  unfold ricci curvature
  simp [Fintype.sum_sum_type,Fintype.sum_unique,gamma,derivativeGamma,bracket,div_eq_mul_inv,←sum_mul]
  ring

#print axioms ricci_horizontal
#print axioms ricci_vertical
#print axioms ricci_mixed_forward
#print axioms ricci_mixed_reverse
end AdS5CFT4.Moduli.CircleKK
