import AdS5CFT4.Protected.GiantDoubleWordPhysical
/-! Exact finite-N two-open-word Gram. The exchange (AB,C) to
(AC,B) swaps the two deleted columns but not rows. The measured
cofactor antisymmetry gives a minus sign; a full color loop is
lost relative to the diagonal, giving normalized overlap −1/N. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MeasureTheory Real
open scoped Classical ComplexConjugate
variable {N:ℕ}

def pairNormSum(N:ℕ):ℂ:=∑p:PairE N,Gaussian.inner (cofactorPair p) (cofactorPair p)

lemma q_norm:doubleInner (qWords (N:=N)) qWords=(N:ℂ)*pairNormSum N:=by
 rw [actual_double_joint_gram,pairNormSum,mul_sum]
 apply sum_congr rfl;intro p _
 rw [sum_eq_single p]
 · simp [qWords,q_Gram]
   ring
 · intro q _ ne
   simp only [qWords,q_Gram]
   rw [if_neg]
   · simp
   · intro H;exact ne (Prod.ext H.1.symm H.2.symm)
 · simp

lemma r_norm:doubleInner (rWords (N:=N)) rWords=(N:ℂ)*pairNormSum N:=by
 rw [actual_double_joint_gram,pairNormSum,mul_sum]
 apply sum_congr rfl;intro p _
 rw [sum_eq_single p]
 · simp [rWords,r_Gram]
   ring
 · intro q _ ne
   simp only [rWords,r_Gram]
   rw [if_neg]
   · simp
   · intro H;exact ne (Prod.ext H.1.symm H.2.symm)
 · simp

theorem exchange_readout:doubleInner (qWords (N:=N)) rWords= -pairNormSum N:=by
 rw [actual_double_joint_gram,pairNormSum,←sum_neg_distrib]
 apply sum_congr rfl;intro p _
 rw [sum_eq_single (crossColumn p.1 p.2)]
 · rw [qWords,rWords,exchange_Gram,if_pos rfl,mul_one]
   have E:cofactorPair (crossColumn p.1 p.2)= -cofactorPair p:=double_column_swap _ _ _ _
   rw [E,cofactor_inner_neg_right]
 · intro q _ ne
   rw [qWords,rWords,exchange_Gram,if_neg ne,mul_zero]
 · simp

lemma sum_unequal(n:ℕ)(a:I (n+2)):
 (∑b:I (n+2),if a≠b then (1:ℂ) else 0)=((n+1:ℕ):ℂ):=by
 have H:(fun b:I (n+2)=>if a≠b then (1:ℂ) else 0)=fun b=>if b≠a then 1 else 0:=by
   funext b
   by_cases E:a=b
   · subst b;simp
   · simp [E,Ne.symm E]
 rw [show (∑b:I (n+2),if a≠b then (1:ℂ) else 0)=(∑b:I (n+2),if b≠a then (1:ℂ) else 0) by rw [H]]
 rw [←sum_filter]
 rw [filter_ne',sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 congr 1

lemma actual_pair_sum(n:ℕ):pairNormSum (n+2)=(n.factorial:ℂ)*((n+2:ℕ):ℂ)^2*((n+1:ℕ):ℂ)^2:=by
 unfold pairNormSum
 have E(p:PairE (n+2)):Gaussian.inner (cofactorPair p) (cofactorPair p)=
  if p.1.1≠p.2.1∧p.1.2≠p.2.2 then (n.factorial:ℂ) else 0:=by
   unfold cofactorPair
   by_cases h:p.1.1=p.2.1
   · rw [h,repeated_row]
     simp [Gaussian.inner,h]
   by_cases H:p.1.2=p.2.2
   · rw [H,repeated_column]
     simp [Gaussian.inner,H]
   simp [h,H,double_cofactor_norm n _ _ _ _ h H]
 simp_rw [E]
 rw [Fintype.sum_prod_type]
 have K(e:Exterior.Edge (n+2)):
  (∑f:Exterior.Edge (n+2),if e.1≠f.1∧e.2≠f.2 then (n.factorial:ℂ) else 0)=
   (n.factorial:ℂ)*((n+1:ℕ):ℂ)^2:=by
   rw [Fintype.sum_prod_type]
   have V(a b:I (n+2)):(if e.1≠a∧e.2≠b then (n.factorial:ℂ) else 0)=
    (n.factorial:ℂ)*(if e.1≠a then 1 else 0)*(if e.2≠b then 1 else 0):=by
    by_cases h:e.1=a <;>by_cases H:e.2=b <;>simp [h,H]
   simp_rw [V,←mul_sum,sum_unequal]
   rw [←sum_mul,←mul_sum,sum_unequal]
   ring
 rw [sum_congr rfl (fun e _=>K e),sum_const,card_univ]
 change (Fintype.card (Fin (n+2)×Fin (n+2))) • _ = _
 rw [Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
 push_cast
 ring

def unitOverlap(n:ℕ):ℂ:=
 doubleInner (qWords (N:=n+2)) rWords/
 ((sqrt (Complex.re (doubleInner (qWords (N:=n+2)) qWords)):ℂ)*
  (sqrt (Complex.re (doubleInner (rWords (N:=n+2)) rWords)):ℂ))

theorem true_normalized_exchange(n:ℕ):
 unitOverlap n= -(1:ℂ)/(n+2:ℕ):=by
 unfold unitOverlap
 rw [q_norm,r_norm,exchange_readout,actual_pair_sum]
 let w:ℝ:=(n.factorial:ℝ)*(n+2)^2*(n+1)^2
 have A:0<w:=by dsimp [w];positivity
 have B:0<(n+2:ℝ)*w:=by positivity
 have C:((n.factorial:ℂ)*((n+2:ℕ):ℂ)^2*((n+1:ℕ):ℂ)^2)=(w:ℂ):=by
   unfold w
   push_cast
   ring
 rw [C]
 have D:((n+2:ℕ):ℂ)*(w:ℂ)=(((n+2:ℝ)*w:ℝ):ℂ):=by
   push_cast
   ring
 rw [D,Complex.ofReal_re,←Complex.ofReal_mul,←pow_two,sq_sqrt B.le]
 push_cast
 field_simp [show (w:ℂ)≠0 by exact_mod_cast A.ne'] <;> ring

#print axioms q_norm
#print axioms exchange_readout
#print axioms true_normalized_exchange
end AdS5CFT4.Protected.GiantCofactor
