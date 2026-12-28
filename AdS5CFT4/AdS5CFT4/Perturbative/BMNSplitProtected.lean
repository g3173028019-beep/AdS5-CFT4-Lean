import AdS5CFT4.Perturbative.BMNModeSplit
/-! # Exact all-rank zero-mode protection through genuine nonplanar splitting.
The daughter contact differences telescope for the constant parent wave.
This independently checks the full normal-ordered one-loop vertex,
including every detached vacuum length, not a planar BPS assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem sum_above_cut {S:Type*} [AddCommMonoid S] (J k:ℕ) (f:ℕ→S):
    (∑ r∈range (J+1),if k<r then f r else 0)=∑ a∈range (J-k),f (k+1+a):=by
  by_cases K:k≤J
  · rw [show J+1=(k+1)+(J-k) by omega,sum_range_add]
    have E:(∑ r∈range (k+1),if k<r then f r else 0)=0:=by
      apply sum_eq_zero;intro r R
      exact if_neg (by have :=mem_range.mp R;omega)
    rw [E,zero_add]
    apply sum_congr rfl
    intro a _
    rw [if_pos (by omega)]
  · rw [show J-k=0 by omega]
    simp only [range_zero,sum_empty]
    apply sum_eq_zero
    intro r R
    rw [if_neg (by have :=mem_range.mp R;omega)]
theorem daughter_shifted (J k:ℕ) (z:ℂ):
    (daughterCut J k z:Pol ι ℂ)=∑ a∈range (J-k),MvPolynomial.C (phase z (k+1+a:ℕ))*
      (two (a+1) (J-k-1-a)-two a (J-k-a)):=by
  unfold daughterCut
  rw [sum_above_cut]
  apply sum_congr rfl
  intro a A
  have H:a<J-k:=mem_range.mp A
  rw [show k+1+a-k=a+1 by omega,show k+1+a-1-k=a by omega,
      show J-(k+1+a)=J-k-1-a by omega,show J-k-1-a+1=J-k-a by omega]
theorem telescope {S:Type*} [AddCommGroup S] (L:ℕ) (f:ℕ→S):
    (∑ a∈range L,(f (a+1)-f a))=f L-f 0:=by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ,ih];abel
theorem daughter_constant (J k:ℕ):(daughterCut J k 1:Pol ι ℂ)=0:=by
  rw [daughter_shifted]
  let v:ℕ→Pol ι ℂ:=fun a=>two a (J-k-a)
  have E:(∑ a∈range (J-k),MvPolynomial.C (phase 1 (k+1+a:ℕ))*
      (two (a+1) (J-k-1-a)-two a (J-k-a)))=
      2*∑ a∈range (J-k),(v (a+1)-v a):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro a A
    have H:a<J-k:=mem_range.mp A
    simp only [phase,one_zpow,v]
    rw [show (1:ℂ)+1=2 by norm_num,map_ofNat]
    rw [show J-k-(a+1)=J-k-1-a by omega]
  rw [E,telescope]
  simp only [v,Nat.sub_self,Nat.sub_zero,two_flip (J-k) 0,sub_self,mul_zero]
theorem finite_rank_zeroMode (J:ℕ):oneLoop (mode J 1:Pol ι ℂ)=0:=by
  rw [actual_mode_action J 1 one_ne_zero (by simp),mode_split_by_length J 1 one_ne_zero (by simp)]
  rw [show energy (1:ℂ)=0 by norm_num [energy]]
  simp [daughter_constant]
end AdS5CFT4.Perturbative.BMN
#print axioms AdS5CFT4.Perturbative.BMN.finite_rank_zeroMode
