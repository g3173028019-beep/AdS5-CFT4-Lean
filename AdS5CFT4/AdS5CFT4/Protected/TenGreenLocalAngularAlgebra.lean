import AdS5CFT4.Moduli.D3Gegenbauer
/-! Exact homogeneous finite double-root sums for the same
Gegenbauer polynomial used in the actual S5 projector. No
division by coincident roots is used until the later separated
angular evaluation. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open Finset AdS5CFT4.Moduli.Multipoles

def oneWeighted (k:ℕ)(z w:ℂ):ℂ:=∑j∈range (k+1),((j:ℂ)+1)*z^j*w^(k-j)
def twoWeighted (k:ℕ)(z w:ℂ):ℂ:=
 ∑j∈range (k+1),(((j:ℂ)+1)*z^j)*((((k-j:ℕ):ℂ)+1)*w^(k-j))

lemma one_step(k:ℕ)(z w:ℂ):
 oneWeighted (k+1) z w=w*oneWeighted k z w+((k:ℂ)+2)*z^(k+1):=by
 unfold oneWeighted
 rw [sum_range_succ,Finset.mul_sum]
 simp only [Nat.sub_self,pow_zero,Nat.cast_add,Nat.cast_one,mul_one]
 have E:(∑j∈range (k+1),((j:ℂ)+1)*z^j*w^(k+1-j))=
   ∑j∈range (k+1),w*(((j:ℂ)+1)*z^j*w^(k-j)):=by
   apply sum_congr rfl;intro j hj
   have hj':j≤k:=by simpa using mem_range.mp hj
   rw [show k+1-j=k-j+1 by omega,pow_succ];ring
 rw [E];ring

lemma two_step(k:ℕ)(z w:ℂ):
 twoWeighted (k+1) z w=w*twoWeighted k z w+oneWeighted (k+1) z w:=by
 unfold twoWeighted
 rw [one_step,sum_range_succ,Finset.mul_sum,oneWeighted,Finset.mul_sum]
 simp only [Nat.sub_self,pow_zero,Nat.cast_zero,zero_add,mul_one,Nat.cast_add,Nat.cast_one]
 rw [←add_assoc,←sum_add_distrib]
 congr 1
 · apply sum_congr rfl;intro j hj
   have hj':j≤k:=by simpa using mem_range.mp hj
   rw [show k+1-j=k-j+1 by omega,pow_succ]
   push_cast;ring
 · ring

lemma one_closed(k:ℕ)(z w:ℂ):
 (w-z)^2*oneWeighted k z w=
 w^(k+2)-((k:ℂ)+2)*w*z^(k+1)+((k:ℂ)+1)*z^(k+2):=by
 induction k with
 | zero=>norm_num [oneWeighted];ring
 | succ k ih=>
   rw [one_step]
   simp only [Nat.cast_succ,show k+1+2=k+2+1 by omega,pow_succ w (k+2),pow_succ z (k+2)]
   rw [show k+1+1=k+2 by omega,pow_succ z (k+1)]
   linear_combination (norm:=ring_nf) w*ih

theorem two_closed(k:ℕ)(z w:ℂ):
 (w-z)^3*twoWeighted k z w=
 ((k:ℂ)+1)*w^(k+3)-((k:ℂ)+3)*z*w^(k+2)+
 ((k:ℂ)+3)*w*z^(k+2)-((k:ℂ)+1)*z^(k+3):=by
 induction k with
 | zero=>norm_num [twoWeighted];ring
 | succ k ih=>
   rw [two_step]
   have H:=one_closed (k+1) z w
   simp only [Nat.cast_succ,show k+1+3=k+3+1 by omega,pow_succ w (k+3),pow_succ z (k+3),
     show k+1+2=k+2+1 by omega,pow_succ w (k+2),pow_succ z (k+2)] at H ⊢
   rw [show k+1+1=k+2 by omega,pow_succ z (k+1)] at H
   linear_combination (norm:=ring_nf) w*ih+(w-z)*H

theorem actual_gegen_roots(k:ℕ)(z w b:ℂ)(hs:z+w=2*b)(hp:z*w=1):
 gegen k b 1=twoWeighted k z w:=by
 rw [roots_G k b 1 z w hs hp,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 rfl

#print axioms two_closed
#print axioms actual_gegen_roots
end AdS5CFT4.Protected.TenGreen.Local
