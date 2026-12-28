import AdS5CFT4.SUSY.USp8ExteriorOperators
/-! Actual symplectic wedge/trace Lefschetz identity on the
unrestricted exterior algebra, derived from real finite CAR
operator relations on each of the four paired directions. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset
section generic
variable {T:Type*}[Ring T]
lemma pair_same_ring(a b c d:T)
 (ac:a*c=1-c*a)(bd:b*d=1-d*b)(ad:a*d= -(d*a))(bc:b*c= -(c*b)):
 (b*a)*(c*d)-(c*d)*(b*a)=1-c*a-d*b:=by
 have E:(b*a)*(c*d)=1-c*a-d*b+(c*d)*(b*a):=by
  calc _=b*(a*c)*d:=by noncomm_ring
       _=b*(1-c*a)*d:=by rw [ac]
       _=b*d-(b*c)*(a*d):=by noncomm_ring
       _=1-d*b-(-c*b)*(-d*a):=by rw [bd,bc,ad];noncomm_ring
       _=1-d*b-c*(b*d)*a:=by noncomm_ring
       _=1-c*a-d*b+(c*d)*(b*a):=by rw [bd];noncomm_ring
 rw [E]
 abel
lemma pair_cross_ring(a b c d:T)
 (ac:a*c= -(c*a))(bd:b*d= -(d*b))(ad:a*d= -(d*a))(bc:b*c= -(c*b)):
 (b*a)*(c*d)-(c*d)*(b*a)=0:=by
 have E:(b*a)*(c*d)=(c*d)*(b*a):=by
  calc _=b*(a*c)*d:=by noncomm_ring
       _=b*(-(c*a))*d:=by rw [ac]
       _= -((b*c)*(a*d)):=by noncomm_ring
       _= -((-c*b)*(-d*a)):=by rw [bc,ad];noncomm_ring
       _= -(c*(b*d)*a):=by noncomm_ring
       _= (c*d)*(b*a):=by rw [bd];noncomm_ring
 rw [E,sub_self]
end generic
theorem same_pair(i:Fin 4):
 pairLower i*pairRaise i-pairRaise i*pairLower i=1-create (p i)*annih (p i)-create (m i)*annih (m i):=by
 exact pair_same_ring _ _ _ _ (mixed_same _) (mixed_same _) (mixed_diff _ _ (p_ne_m i i)) (mixed_diff _ _ (p_ne_m i i).symm)
theorem cross_pair(i j:Fin 4)(h:i≠j):pairLower i*pairRaise j-pairRaise j*pairLower i=0:=by
 exact pair_cross_ring _ _ _ _ (mixed_diff _ _ (fun H=>h (p_inj H)))
   (mixed_diff _ _ (fun H=>h (m_inj H))) (mixed_diff _ _ (p_ne_m i j)) (mixed_diff _ _ (p_ne_m j i).symm)
theorem pair_bracket(i j:Fin 4):
 pairLower i*pairRaise j-pairRaise j*pairLower i=
 if i=j then 1-create (p i)*annih (p i)-create (m i)*annih (m i) else 0:=by
 by_cases h:i=j
 · subst j;simpa using same_pair i
 · rw [if_neg h];exact cross_pair i j h
theorem lefschetz_comm:
 contract*lefschetz-lefschetz*contract=(4:ℂ) • (1:Op)-number:=by
 have E:contract*lefschetz-lefschetz*contract=
   ∑i:Fin 4,∑j:Fin 4,(pairLower i*pairRaise j-pairRaise j*pairLower i):=by
  unfold contract lefschetz
  simp_rw [sum_mul,mul_sum,sum_sub_distrib]
  congr 1
  rw [sum_comm]
 rw [E]
 simp_rw [pair_bracket]
 have H(i:Fin 4):(∑j:Fin 4,if i=j then 1-create (p i)*annih (p i)-create (m i)*annih (m i) else 0)=
   1-create (p i)*annih (p i)-create (m i)*annih (m i):=by rw [sum_ite_eq];simp
 simp_rw [H,sum_sub_distrib]
 have Z:number=(∑i:Fin 4,create (p i)*annih (p i))+(∑i:Fin 4,create (m i)*annih (m i)):=by
  unfold number
  exact Fin.sum_univ_add (fun i:Fin (4+4)=>create i*annih i)
 rw [Z]
 change (∑i:Fin 4,(1:Op))-(∑i:Fin 4,create (p i)*annih (p i))-(∑i:Fin 4,create (m i)*annih (m i))=_
 simp only [sum_const,card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ]
 norm_num
 abel
#print axioms same_pair
#print axioms cross_pair
#print axioms lefschetz_comm
end AdS5CFT4.SUSY.USp8
