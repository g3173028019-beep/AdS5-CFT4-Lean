import AdS5CFT4.Protected.SO6SingletSecondRow
/-! Independent actual evaluation of the four singlets on two nonzero
trace-free real-flavor matrices. It will be used to distinguish the true
four-state space from a merely formal 4×4 mixing table. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def twoField(X Y:Matrix ι ι ℂ)(s:F):Matrix ι ι ℂ:=if s=0 then X else if s=1 then Y else 0
def evalTwo(X Y:Matrix ι ι ℂ):P ι→+*ℂ:=eval (fun e=>twoField X Y e.1 e.2.1 e.2.2)

lemma eval_two_field(X Y:Matrix ι ι ℂ)(s:F):
 (evalTwo X Y).mapMatrix (field s)=twoField X Y s:=by
 ext i j
 simp [evalTwo,field]

lemma eval_two_tracefree(X Y:Matrix ι ι ℂ)(HX:X.trace=0)(HY:Y.trace=0)(s:F):
 evalTwo X Y (field s).trace=0:=by
 rw [AddMonoidHom.map_trace]
 change ((evalTwo X Y).mapMatrix (field s)).trace=_
 rw [eval_two_field]
 unfold twoField
 split_ifs <;>simp [HX,HY]

lemma eval_two_pair(X Y:Matrix ι ι ℂ)(s t:F):
 evalTwo X Y (T s t)=(twoField X Y s*twoField X Y t).trace:=by
 unfold T tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 rw [AddMonoidHom.map_trace]
 change ((evalTwo X Y).mapMatrix (_*_)).trace=_
 rw [map_mul,eval_two_field,eval_two_field]

lemma eval_two_four(X Y:Matrix ι ι ℂ)(s t u v:F):
 evalTwo X Y (tr [s,t,u,v])=
 (twoField X Y s*(twoField X Y t*(twoField X Y u*twoField X Y v))).trace:=by
 unfold tr word
 simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 rw [AddMonoidHom.map_trace]
 change ((evalTwo X Y).mapMatrix (_*(_*(_*_)))).trace=_
 rw [map_mul,map_mul,map_mul,eval_two_field,eval_two_field,eval_two_field,eval_two_field]

theorem actual_two_matrix_values(X Y:Matrix ι ι ℂ):
 evalTwo X Y A=(X*X*(X*X)).trace+(Y*Y*(Y*Y)).trace+2*(X*X*(Y*Y)).trace ∧
 evalTwo X Y B=(X*X*(X*X)).trace+(Y*Y*(Y*Y)).trace+2*(X*Y*(X*Y)).trace ∧
 evalTwo X Y C2=((X*X).trace+(Y*Y).trace)^2 ∧
 evalTwo X Y E2=(X*X).trace^2+(Y*Y).trace^2+2*(X*Y).trace^2:=by
 constructor
 · simp only [A,blocked,map_sum,eval_two_four]
   simp [Fin.sum_univ_succ,twoField,←Matrix.mul_assoc]
   have H:(Y*Y*X*X).trace=(X*X*Y*Y).trace:=by
     simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Y*Y) (X*X)
   rw [H]
   ring
 constructor
 · simp only [B,alternating,map_sum,eval_two_four]
   simp [Fin.sum_univ_succ,twoField,←Matrix.mul_assoc,Matrix.trace_mul_comm (Y*X) (Y*X)]
   have H:(Y*X*Y*X).trace=(X*Y*X*Y).trace:=by
     simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Y (X*(Y*X))
   rw [H]
   ring
 constructor
 · simp [C2,K,map_mul,map_sum,eval_two_pair,twoField,Fin.sum_univ_succ,pow_two]
 · simp [E2,map_sum,map_mul,eval_two_pair,twoField,Fin.sum_univ_succ,
     Matrix.trace_mul_comm Y X,pow_two]
   ring

#print axioms actual_two_matrix_values
end AdS5CFT4.Protected.SixSinglet
