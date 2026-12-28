import AdS5CFT4.Protected.SingleBridgeFullMeasure

/-! Actual holomorphic directional derivative of the original
 matrix polynomial, and literal single-line polarization of
 its adjoint short leg. The short anti-holomorphic coefficient
 is the conjugate of the directional derivative at A along B†;
 thus its physical matrix orientation is A†+v B. This works
 for arbitrary trace polynomials and complex coefficients. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def directionalValue(S:P N)(a b:Edge N→ℂ)(t:ℂ):ℂ:=eval (fun e=>a e+t*b e) S

def directionalJet(S:P N)(a b:Edge N→ℂ):ℂ:=∑e:Edge N,b e*eval a (pderiv e S)

theorem actual_directional_value(S:P N)(a b:Edge N→ℂ):
 HasDerivAt (directionalValue S a b) (directionalJet S a b) 0:=by
 induction S using MvPolynomial.induction_on with
 | C c=>
   rw [show directionalValue (C c:P N) a b=(fun _=>c) by funext t;simp [directionalValue]]
   simpa [directionalJet] using hasDerivAt_const (0:ℂ) c
 | add F G hf hg=>
   have E:directionalJet (F+G) a b=directionalJet F a b+directionalJet G a b:=by
    simp [directionalJet,map_add,mul_add,sum_add_distrib]
   rw [E]
   rw [show directionalValue (F+G) a b=directionalValue F a b+directionalValue G a b by funext t;simp [directionalValue]]
   exact hf.add hg
 | mul_X F j hF=>
   have H:HasDerivAt (fun t:ℂ=>a j+t*b j) (b j) 0:=by simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (b j)).const_add (a j))
   have E:directionalJet (F*X j) a b=directionalJet F a b*a j+eval a F*b j:=by
    unfold directionalJet
    simp_rw [pderiv_mul,map_add,map_mul,eval_X,mul_add,sum_add_distrib]
    have L:(∑e:Edge N,b e*(eval a (pderiv e F)*a j))=(∑e:Edge N,b e*eval a (pderiv e F))*a j:=by
     rw [sum_mul];apply sum_congr rfl;intro e he;ring
    have R:(∑e:Edge N,b e*(eval a F*eval a (pderiv e (X j))))=eval a F*b j:=by
     rw [sum_eq_single j]
     · simp [pderiv_X,Pi.single_apply];ring
     · intro e he hne;simp [pderiv_X,Pi.single_apply,hne,Ne.symm hne]
     · simp
    rw [L,R]
   rw [E]
   have K:=hF.mul H
   have E0:directionalValue F a b 0=eval a F:=by simp [directionalValue]
   rw [E0,zero_mul,add_zero] at K
   rw [show directionalValue (F*X j) a b=directionalValue F a b*(fun t=>a j+t*b j) by funext t;simp [directionalValue]]
   exact K

def shortPolar(S:P N)(A B:Mat N):ℂ:=
 conj (deriv (directionalValue S (fun e=>A e.1 e.2) (fun e=>conj (B e.2 e.1))) 0)

theorem actual_short_polarization(S:P N)(A B:Mat N):shortPolar S A B=
 ∑e:Edge N,conj (eval (fun f=>A f.1 f.2) (pderiv (swapEdge e) S))*B e.1 e.2:=by
 rw [shortPolar,(actual_directional_value _ _ _).deriv,directionalJet,map_sum]
 rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj
 change conj (conj (B i j)*eval (fun f=>A f.1 f.2) (pderiv (j,i) S))=conj (eval (fun f=>A f.1 f.2) (pderiv (j,i) S))*B i j
 have K:conj (conj (B i j))=B i j:=star_star _
 rw [map_mul,K];ring

lemma centered_long_B(z:Fin 3×Edge N→ℂ)(F:P N)(h:centerDeriv F=0):
 eval (fun e=>∑a∈triB,z (a,e)) F=eval (fun e=>triCenter z 1 e.1 e.2+triCenter z 2 e.1 e.2) F:=by
 rw [eval_ground_center F h]
 let U:Mat N:=fun i j=>z (1,(i,j))
 let V:Mat N:=fun i j=>z (2,(i,j))
 have E:(fun i j=>∑a∈triB,z (a,(i,j)):Mat N)=U+V:=by
  ext i j;change (∑a∈triB,z (a,(i,j)))=U i j+V i j;simp [triB,U,V]
 rw [E]
 change (eval (fun e=>tracelessPart (U+V) e.1 e.2) F)=_
 rw [center_sum N U V]
 rfl
lemma centered_long_A(z:Fin 3×Edge N→ℂ)(F:P N)(h:centerDeriv F=0):
 eval (fun e=>∑a∈triA,z (a,e)) F=eval (fun e=>triCenter z 0 e.1 e.2+triCenter z 2 e.1 e.2) F:=by
 rw [eval_ground_center F h]
 let U:Mat N:=fun i j=>z (0,(i,j))
 let V:Mat N:=fun i j=>z (2,(i,j))
 have E:(fun i j=>∑a∈triA,z (a,(i,j)):Mat N)=U+V:=by
  ext i j;change (∑a∈triA,z (a,(i,j)))=U i j+V i j;simp [triA,U,V]
 rw [E]
 change (eval (fun e=>tracelessPart (U+V) e.1 e.2) F)=_
 rw [center_sum N U V]
 rfl

theorem original_all_centered_single_bridge(S F G:P N)(hS:centerDeriv S=0)(hF:centerDeriv F=0)(hG:centerDeriv G=0):
 joinedWick S F G=∫z:Fin 3×Edge N→ℂ,
 shortPolar S (triCenter z 0) (triCenter z 1)*
  conj (eval (fun e=>triCenter z 1 e.1 e.2+triCenter z 2 e.1 e.2) F)*
  eval (fun e=>triCenter z 0 e.1 e.2+triCenter z 2 e.1 e.2) G
  ∂Gaussian.ensemble (Fin 3×Edge N):=by
 rw [literal_joined_Wick S F G hS]
 apply integral_congr_ae
 filter_upwards [] with z
 rw [actual_short_polarization,centered_long_B z F hF,centered_long_A z G hG]

#print axioms actual_directional_value
#print axioms actual_short_polarization
#print axioms original_all_centered_single_bridge
end AdS5CFT4.Protected.OneBridge
