import AdS5CFT4.Protected.L5ActualSingleRows
import AdS5CFT4.Protected.L5TracefreeCoordinates
noncomputable section
namespace AdS5CFT4.Protected.L5Actual
open HoloTrace Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly Coord letter)
open scoped Classical BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def field (l:ι→ℂ)(i j:ι)(f:Fin 3):Matrix ι ι ℂ:=if f=0 then diagonal l else if f=1 then single i j 1 else single j i 1
def evaluate(l:ι→ℂ)(i j:ι):Poly (Fin 3) ι→+*ℂ:=MvPolynomial.eval (fun e:Coord (Fin 3) ι=>field l i j e.1 e.2.1 e.2.2)
lemma eval_letter(l:ι→ℂ)(i j:ι)(f:Fin 3):(evaluate l i j).mapMatrix (letter (ι:=ι) f)=field l i j f:=by ext a b;simp [RingHom.mapMatrix_apply,evaluate,letter]
lemma word_rep(k:ℕ):(word (List.replicate k (0:Fin 3)):PM (Fin 3) ι)=letter 0^k:=by
 induction k with
 | zero=>simp [word]
 | succ k ih=>rw [List.replicate_succ,word,ih,pow_succ']
def pattern(p q:ℕ):W:=[2]++List.replicate p 0++[1]++List.replicate q 0
lemma word_pattern(p q:ℕ):(word (pattern p q):PM (Fin 3) ι)=letter 2*letter 0^p*letter 1*letter 0^q:=by
 simp [pattern,word_append,word_rep,word,Matrix.mul_assoc]
theorem eval_pattern(l:ι→ℂ)(i j:ι)(p q:ℕ):evaluate l i j (obs (pattern p q))=l i^p*l j^q:=by
 rw [obs,AddMonoidHom.map_trace]
 change ((evaluate l i j).mapMatrix (word (pattern p q))).trace=_
 rw [word_pattern]
 simp only [map_mul,map_pow,eval_letter]
 simp only [field,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,show (1:Fin 3)≠0 by decide,if_neg,if_pos,if_false,eq_self,Matrix.single_mul_mul_single,Matrix.trace_single_mul,Matrix.diagonal_pow,Matrix.diagonal_apply,one_mul,mul_one,smul_eq_mul,Pi.pow_apply]
lemma eval_S1(l:ι→ℂ)(i j:ι):evaluate l i j S1=l j^3-l i^3:=by
 change evaluate l i j (obs (pattern 0 3)-obs (pattern 3 0))=_
 rw [map_sub,eval_pattern,eval_pattern];ring
lemma eval_S2(l:ι→ℂ)(i j:ι):evaluate l i j S2=l i*l j^2-l i^2*l j:=by
 change evaluate l i j (obs (pattern 1 2)-obs (pattern 2 1))=_
 rw [map_sub,eval_pattern,eval_pattern];ring
lemma eval_K(l:ι→ℂ)(i j:ι):evaluate l i j K=l j-l i:=by
 change evaluate l i j (obs (pattern 0 1)-obs (pattern 1 0))=_
 rw [map_sub,eval_pattern,eval_pattern];ring
lemma eval_Q(l:ι→ℂ)(i j:ι):evaluate l i j Q=∑a:ι,l a^2:=by
 rw [Q,obs,AddMonoidHom.map_trace]
 change ((evaluate l i j).mapMatrix (word [0,0])).trace=_
 rw [show (word [0,0]:PM (Fin 3) ι)=letter 0^2 by simp [word,pow_two],map_pow,eval_letter]
 simp [field,Matrix.diagonal_pow,Matrix.trace,Matrix.diag]
lemma eval_D(l:ι→ℂ)(i j:ι):evaluate l i j D=(∑a:ι,l a^2)*(l j-l i):=by rw [D,map_mul,eval_Q,eval_K]
lemma eval_singleton(l:ι→ℂ)(i j:ι)(h:i≠j)(T:∑a:ι,l a=0)(f:Fin 3):evaluate l i j (obs [f])=0:=by
 rw [obs,AddMonoidHom.map_trace]
 change ((evaluate l i j).mapMatrix (word [f])).trace=0
 rw [show (word [f]:PM (Fin 3) ι)=letter f by simp [word],eval_letter]
 fin_cases f <;> simp [field,Matrix.trace_diagonal,Matrix.trace_single_eq_of_ne,h,Ne.symm h,T]
theorem eval_centered{N:ℕ}(l:Fin N→ℂ)(i j:Fin N)(h:i≠j)(T:∑a:Fin N,l a=0)(A:Poly (Fin 3) (Fin N)):
 evaluate l i j (center N A)=evaluate l i j A:=by
 have le:(traceIdeal:Ideal (Poly (Fin 3) (Fin N)))≤RingHom.ker (evaluate l i j):=by
  apply Ideal.span_le.mpr;rintro _ ⟨f,rfl⟩;exact eval_singleton l i j h T f
 have K:=le (Ideal.Quotient.eq.mp (mk_center A))
 change evaluate l i j (center N A-A)=0 at K
 rwa [map_sub,sub_eq_zero] at K
#print axioms eval_pattern
#print axioms eval_centered
end AdS5CFT4.Protected.L5Actual
