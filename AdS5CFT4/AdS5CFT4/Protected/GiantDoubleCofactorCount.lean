import AdS5CFT4.Protected.GiantDoubleCofactorExpansion
/-! Exact two prescribed coordinates in a full color permutation.
The conditional row-swap bijection fixes the first prescribed
coordinate. Every second value other than the first occurs in
the partition; no independent minor variables or asymptotics. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset
open scoped Classical
variable {N:ℕ}

lemma second_fiber_card_equal(a b c d e:I N)(hc:c≠a)(he:e≠a):
 (fiber2 a b c d).card=(fiber2 a b e d).card:=by
 refine Finset.card_nbij' (fun p=>p.trans (Equiv.swap c e)) (fun p=>p.trans (Equiv.swap c e)) ?_ ?_ ?_ ?_
 · intro p hp
   have H:p b=a∧p d=c:=by simpa [fiber2] using hp
   change p.trans (Equiv.swap c e)∈fiber2 a b e d
   simp [fiber2,H,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hc.symm he.symm]
 · intro p hp
   have H:p b=a∧p d=e:=by simpa [fiber2] using hp
   change p.trans (Equiv.swap c e)∈fiber2 a b c d
   simp [fiber2,H,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hc.symm he.symm]
 · intro p hp
   change (p.trans (Equiv.swap c e)).trans (Equiv.swap c e)=p
   rw [Equiv.trans_assoc,Equiv.swap_swap,Equiv.trans_refl]
 · intro p hp
   change (p.trans (Equiv.swap c e)).trans (Equiv.swap c e)=p
   rw [Equiv.trans_assoc,Equiv.swap_swap,Equiv.trans_refl]

lemma second_fiber_partition(a b d:I N)(H:b≠d):
 (∑c∈univ.erase a,(fiber2 a b c d).card)=(fiber a b).card:=by
 have K:=Finset.sum_card_fiberwise_eq_card_filter (fiber a b) (univ.erase a) (fun p=>p d)
 have F:(fiber a b).filter (fun p=>p d∈univ.erase a)=fiber a b:=by
  apply filter_true_of_mem
  intro p hp
  have E:p b=a:=by simpa [fiber] using hp
  have D:p d≠a:=by intro J;exact H (p.injective (E.trans J.symm))
  simp [D]
 rw [F] at K
 convert K using 1
 apply sum_congr rfl
 intro c _
 congr 1
 ext p;simp [fiber,fiber2]

theorem count_two(n:ℕ)(a b c d:I (n+2))(h:a≠c)(H:b≠d):
 (fiber2 a b c d).card=n.factorial:=by
 have K:=second_fiber_partition a b d H
 rw [fiber_card (n+1)] at K
 have E:(∑e∈univ.erase a,(fiber2 a b e d).card)=(n+1)*(fiber2 a b c d).card:=by
  rw [sum_congr rfl (fun e he=> second_fiber_card_equal a b e d c (mem_erase.mp he).1 h.symm),sum_const,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
 rw [E,Nat.factorial_succ] at K
 exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) K

#print axioms count_two
end AdS5CFT4.Protected.GiantCofactor
