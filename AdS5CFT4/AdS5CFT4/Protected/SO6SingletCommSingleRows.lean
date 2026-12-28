import AdS5CFT4.Protected.SO6SingletCommCut
/-! Actual first scalar interaction term on the two singlet
length-four single traces. Opposite cut arcs are both single fields
and vanish only after true traceless evaluation. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma commCut_same(s:F)(V W:PM ι):commCut s s V W=0:=by
 simp [commCut,bracket]

lemma commCut_adj(s t:F)(W:PM ι):
 commCut s t 1 W= -(2*(Fintype.card ι:P ι))*(bracket (field s) (field t)*W).trace:=by
 simp [commCut,bracket,Matrix.trace_sub,Matrix.trace_mul_comm (field s) (field t),sub_mul]
 ring

lemma commCut_opp(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u v:F):
 φ (commCut s t (field u) (field v))=0:=by
 simp [commCut,T₀]

lemma abstract_block_swap(X Y:PM ι):
 (X*(X*(Y*Y))).trace=(Y*(Y*(X*X))).trace:=by
 rw [←Matrix.mul_assoc X X (Y*Y),←Matrix.mul_assoc Y Y (X*X)]
 exact Matrix.trace_mul_comm _ _
lemma abstract_alternating_swap(X Y:PM ι):
 (X*(Y*(X*Y))).trace=(Y*(X*(Y*X))).trace:=by
 calc
  _ = ((Y*(X*Y))*X).trace := Matrix.trace_mul_comm _ _
  _ = _ := by rw [Matrix.mul_assoc Y (X*Y) X,Matrix.mul_assoc X Y X]
lemma blocked_symm(s t:F):(blocked s t:P ι)=blocked t s:=by
 unfold blocked tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 exact abstract_block_swap (field s) (field t)
lemma alternating_symm(s t:F):(alternating s t:P ι)=alternating t s:=by
 unfold alternating tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 exact abstract_alternating_swap (field s) (field t)

lemma comm_right(s t:F):(bracket (field s) (field t)*(field s*field t):PM ι).trace=
 alternating s t-blocked s t:=by
 unfold alternating blocked tr word
 simp only [bracket,sub_mul,Matrix.trace_sub,List.map_cons,List.map_nil,
   List.prod_cons,List.prod_nil,mul_one,Matrix.mul_assoc]
 rw [Matrix.trace_mul_comm (field t) (field s*(field s*field t))]
 simp only [Matrix.mul_assoc]

lemma comm_left(s t:F):(bracket (field s) (field t)*(field t*field s):PM ι).trace=
 blocked s t-alternating s t:=by
 have H:=comm_right (ι:=ι) t s
 rw [blocked_symm t s,alternating_symm t s] at H
 simp only [bracket,sub_mul,Matrix.trace_sub] at H ⊢
 linear_combination -H

theorem comm_blocked(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t:F):
 φ (commVertex (blocked s t))=4*(Fintype.card ι:ℂ)*φ (blocked s t-alternating s t):=by
 change φ (commVertex (tr [s,s,t,t]))=_
 rw [actual_comm_trace4]
 simp only [commCut_same,map_neg,map_add,map_zero,zero_add,add_zero,commCut_opp φ T₀,
    commCut_adj,map_mul,map_natCast,map_ofNat,comm_left]
 rw [blocked_symm t s,alternating_symm t s]
 ring

theorem comm_alternating(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t:F):
 φ (commVertex (alternating s t))=8*(Fintype.card ι:ℂ)*φ (alternating s t-blocked s t):=by
 change φ (commVertex (tr [s,t,s,t]))=_
 rw [actual_comm_trace4]
 simp only [commCut_same,map_neg,map_add,map_zero,zero_add,add_zero,commCut_opp φ T₀,
    commCut_adj,map_mul,map_natCast,map_ofNat,comm_right]
 rw [blocked_symm t s,alternating_symm t s]
 ring

#print axioms comm_blocked
#print axioms comm_alternating
end AdS5CFT4.Protected.SixSinglet
