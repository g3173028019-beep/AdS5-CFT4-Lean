import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Complex.Basic
/-! The actual light-ray projector of Korchemsky arXiv:1609.08164
Eq. (2.13),(4.18): expand (z₁-z₂)^(S+2) against two triple
propagator Taylor series. Only k=2,…,S can contribute to the
coefficient z₁^S z₂^S. The all-spin signed coefficient is
exactly 6 δ_{S,2}, not a fitted selection rule. -/
noncomputable section
namespace AdS5CFT4.SUSY.InstantonTwist
open Finset

lemma triple_choose_product(n r:ℕ)(h:r≤n):
 (n+4).choose (r+2)*(r+2).choose 2*(n+2-r).choose 2=
 (n+4).choose 2*(n+2).choose 2*n.choose r:=by
 have H1:2≤r+2:=by omega
 have H2:2≤n+2-r:=by omega
 have H3:r≤n+2:=by omega
 have H4:n-r≤n:=Nat.sub_le _ _
 have A:((n+4)-2)=n+2:=by omega
 have B:r+2-2=r:=by omega
 have C:n+2-r-2=n-r:=by omega
 rw [Nat.choose_mul H1,A,B]
 have M:(n+2).choose r=(n+2).choose (n+2-r):=(Nat.choose_symm H3).symm
 have J:n.choose (n-r)=n.choose r:=Nat.choose_symm h
 rw [mul_assoc,M,Nat.choose_mul H2,C,show n+2-2=n by omega,J,mul_assoc]
lemma alternating_choose(n:ℕ):
 (∑k∈range (n+1),(-1:ℂ)^k*(n.choose k:ℂ))=if n=0 then 1 else 0:=by
 have H:=add_pow (-1:ℂ) 1 n
 simp only [neg_add_cancel,one_pow,mul_one] at H
 rw [←H]
 by_cases h:n=0 <;>simp [h]

def tripleSpinCoeff(S:ℕ):ℂ:=
 ∑k∈range (S+3), if 2≤k∧k≤S then
    (-1:ℂ)^k*(S+2).choose k*(k.choose 2)*((S+2-k).choose 2) else 0

theorem actual_triple_spin_coefficient(S:ℕ):
 tripleSpinCoeff S=if S=2 then 6 else 0:=by
 by_cases h:S<2
 · unfold tripleSpinCoeff
   rw [sum_eq_zero]
   · simp [show S≠2 by omega]
   · intro k hk;rw [if_neg (by omega)]
 · obtain ⟨n,rfl⟩:∃n,S=n+2:=⟨S-2,by omega⟩
   unfold tripleSpinCoeff
   rw [←sum_subset (show Ico 2 (n+3)⊆range (n+2+3) by intro k hk;simp at hk ⊢;omega)]
   · rw [sum_Ico_eq_sum_range,show n+3-2=n+1 by omega]
     have H(k:ℕ)(hk:k∈range (n+1)):
        (if 2≤k+2∧k+2≤n+2 then
         (-1:ℂ)^(k+2)*(n+2+2).choose (k+2)*((k+2).choose 2)*((n+2+2-(k+2)).choose 2) else 0)=
        ((n+4).choose 2:ℂ)*((n+2).choose 2:ℂ)*((-1:ℂ)^k*(n.choose k:ℂ)):=by
       have K:k≤n:=by simp at hk;omega
       rw [if_pos ⟨by omega,by omega⟩,show n+2+2-(k+2)=n+2-k by omega,pow_add]
       norm_num
       have E:((n+4).choose (k+2):ℂ)*((k+2).choose 2:ℂ)*((n+2-k).choose 2:ℂ)=
          ((n+4).choose 2:ℂ)*((n+2).choose 2:ℂ)*(n.choose k:ℂ):=by
         exact_mod_cast triple_choose_product n k K
       calc _=(-1:ℂ)^k * (((n+4).choose (k+2):ℂ)*((k+2).choose 2:ℂ)*((n+2-k).choose 2:ℂ)):=by ring
            _=_:=by rw [E];ring
     rw [sum_congr rfl (fun k hk=>by simpa only [Nat.add_comm 2 k] using H k hk),←mul_sum,alternating_choose]
     by_cases E:n=0
     · subst n;norm_num [Nat.choose]
     · simp [E]
   · intro k hk hnot
     rw [if_neg]
     simp at hnot
     omega

#print axioms triple_choose_product
#print axioms actual_triple_spin_coefficient
end AdS5CFT4.SUSY.InstantonTwist
