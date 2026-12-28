import AdS5CFT4.Protected.GiantCofactorExpansion

/-! Exact all-color covariance of the original cofactor entries. No
assignment of independent cofactors is made: orthogonality comes from
their distinct actual missing row / column monomial graph. Equal
fiber cardinalities follow by an actual row permutation, and their
union is the original full permutation set. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MvPolynomial MeasureTheory
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma fiber_card_equal(a c b:I N):(fiber a b).card=(fiber c b).card:=by
 refine Finset.card_nbij' (fun p=>p.trans (Equiv.swap a c)) (fun p=>p.trans (Equiv.swap a c)) ?_ ?_ ?_ ?_
 · intro p hp
   have H:p b=a:=by simpa [fiber] using hp
   change p.trans (Equiv.swap a c)∈fiber _ b
   simp [fiber,H,Equiv.trans_apply]
 · intro p hp
   have H:p b=c:=by simpa [fiber] using hp
   change p.trans (Equiv.swap a c)∈fiber _ b
   simp [fiber,H,Equiv.trans_apply]
 · intro p hp
   change (p.trans (Equiv.swap a c)).trans (Equiv.swap a c)=p
   rw [Equiv.trans_assoc,Equiv.swap_swap,Equiv.trans_refl]
 · intro p hp
   change (p.trans (Equiv.swap a c)).trans (Equiv.swap a c)=p
   rw [Equiv.trans_assoc,Equiv.swap_swap,Equiv.trans_refl]

theorem fiber_card(n:ℕ)(a b:I (n+1)):(fiber a b).card=n.factorial:=by
 have H:=Finset.sum_card_fiberwise_eq_card_filter (univ:Finset (Perm (n+1))) (univ:Finset (I (n+1))) (fun p=>p b)
 change (∑c:I (n+1),(fiber c b).card)=_ at H
 simp only [Finset.mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_perm,Fintype.card_fin] at H
 have S:(∑c:I (n+1),(fiber c b).card)=(n+1)*(fiber a b).card:=by
  rw [sum_congr rfl (fun c _=>fiber_card_equal c a b),sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl
 rw [S,Nat.factorial_succ] at H
 exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) H

lemma inner_sums{α β:Type*}(s:Finset α)(t:Finset β)(F:α→P N)(G:β→P N):
 Gaussian.inner (∑i∈s,F i) (∑j∈t,G j)=∑i∈s,∑j∈t,Gaussian.inner (F i) (G j):=by
 simp_rw [Gaussian.inner,map_sum,Finset.sum_mul,Finset.mul_sum]
 rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>Gaussian.integrable_pair (F i) (G j)))]
 simp_rw [integral_finsetSum _ (fun j _=>Gaussian.integrable_pair _ (G j))]

lemma atom_inner(s t:Finset (Exterior.Edge N))(a b:ℂ):
 Gaussian.inner (monomial (Exterior.occ s) a:P N) (monomial (Exterior.occ t) b)=if s=t then conj a*b else 0:=by
 have E(d:Exterior.Edge N→₀ℕ)(x:ℂ)(z:Exterior.Edge N→ℂ):
  eval z (monomial d x)=x*Gaussian.wave d z:=by
  simp [eval_monomial,Gaussian.wave,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
 simp_rw [Gaussian.inner,E,map_mul]
 rw [show (fun X:Exterior.Edge N→ℂ=>conj a*conj (Gaussian.wave (Exterior.occ s) X)*(b*Gaussian.wave (Exterior.occ t) X))=
     (fun X=>(conj a*b)*(conj (Gaussian.wave (Exterior.occ s) X)*Gaussian.wave (Exterior.occ t) X)) by funext X;ring]
 rw [integral_const_mul,Gaussian.wave_moment]
 by_cases H:s=t <;>simp [Exterior.occ_inj.eq_iff,Exterior.unit_mult,H]

theorem cofactor_covariance(n:ℕ)(a b c d:I (n+1)):
 Gaussian.inner (cofactor a b) (cofactor c d)=if a=c ∧ b=d then (n.factorial:ℂ) else 0:=by
 rw [actual_expansion,actual_expansion,inner_sums]
 simp_rw [atom_inner]
 by_cases H:a=c ∧ b=d
 · obtain ⟨rfl,rfl⟩:=H
   rw [if_pos ⟨rfl,rfl⟩]
   have T(p:Perm (n+1))(hp:p∈fiber a b):
     (∑q∈fiber a b,if graph b p=graph b q then conj (sign p)*sign q else 0)=1:=by
    rw [sum_eq_single p]
    · simp [sign_unit]
    · intro q hq ne
      have K:graph b p≠graph b q:=by
       intro E
       exact ne (graph_identifies a b a b p q (by simpa [fiber] using hp) (by simpa [fiber] using hq) E).2.2.symm
      simp [K]
    · intro E;exact (E hp).elim
   rw [sum_congr rfl T,sum_const,nsmul_eq_mul, mul_one,fiber_card]
 · rw [if_neg H]
   apply Finset.sum_eq_zero
   intro p hp
   apply Finset.sum_eq_zero
   intro q hq
   have E:graph b p≠graph d q:=by
    intro E
    have K:=graph_identifies a b c d p q (by simpa [fiber] using hp) (by simpa [fiber] using hq) E
    exact H ⟨K.1,K.2.1⟩
   simp [E]

#print axioms cofactor_covariance
end AdS5CFT4.Protected.GiantCofactor
