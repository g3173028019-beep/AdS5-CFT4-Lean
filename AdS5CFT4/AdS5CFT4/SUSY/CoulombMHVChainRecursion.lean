import AdS5CFT4.SUSY.CoulombMHVCutComposition
/-! Each composition of Q positive pairs describes an ordered
chain of vertices between the two negative external legs.
After factoring the common nonzero normalization, its
coefficient is (-4)^(length−1) times the product of its
constant-field coefficients. Prove the unique vanishing
sequence for the genuine finite composition sum. Diagram
classification and vertex-source conventions are separated
from the algebraic result. -/
noncomputable section
namespace AdS5CFT4.SUSY.Ward.CoulombAll
open Finset
open scoped BigOperators
def predicted (c:ℂ)(q:ℕ):ℂ:=4^(q-1)*c^q
def chainTerm (f:ℕ→ℂ){q:ℕ}(b:Composition q):ℂ:=
  (-4:ℂ)^(b.length-1)*∏i:Fin b.length,f (b.blocksFun i)
def fromCut (q:ℕ)(s:Finset (Fin (q-1))):Composition q:=(cutEquiv q).symm s
lemma from_cut_length (q:ℕ)(H:0<q)(s:Finset (Fin (q-1))):(fromCut q s).length-1=s.card:=by
  rw [←actual_cut_count q H,fromCut,Equiv.apply_symm_apply]
def chainSum (f:ℕ→ℂ)(q:ℕ):ℂ:=∑s:Finset (Fin (q-1)),chainTerm f (fromCut q s)

lemma block_shift_sum {q:ℕ}(b:Composition q):
    (∑i:Fin b.length,(b.blocksFun i-1))=q-b.length:=by
  have E:(∑i:Fin b.length,(b.blocksFun i-1))+b.length=q:=by
    calc
      _=∑i:Fin b.length,((b.blocksFun i-1)+1):=by rw [sum_add_distrib];simp
      _=∑i:Fin b.length,b.blocksFun i:=by
        apply sum_congr rfl
        intro i _
        have H:=b.one_le_blocksFun i
        omega
      _=q:=b.sum_blocksFun
  omega

theorem predicted_chain (c:ℂ){q:ℕ}(H:0<q)(b:Composition q):
    chainTerm (predicted c) b=(-1:ℂ)^(b.length-1)*predicted c q:=by
  have D:0<b.length:=b.length_pos_iff.mpr H
  have B:b.length≤q:=b.length_le
  unfold chainTerm predicted
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,block_shift_sum,b.sum_blocksFun]
  rw [show (-4:ℂ)=(-1)*4 by ring,mul_pow]
  calc
    _=(-1:ℂ)^(b.length-1)*(4^(b.length-1)*4^(q-b.length))*c^q:=by ring
    _=_:=by rw [←pow_add,show b.length-1+(q-b.length)=q-1 by omega];ring

theorem predicted_cancels (c:ℂ)(q:ℕ)(H:1<q):chainSum (predicted c) q=0:=by
  unfold chainSum
  simp_rw [predicted_chain c (show 0<q by omega)]
  rw [←sum_mul]
  simp_rw [from_cut_length q (show 0<q by omega)]
  rw [alternating_cuts q H,zero_mul]

lemma single_chain (f:ℕ→ℂ)(q:ℕ)(H:0<q):
    chainTerm f (Composition.single q H)=f q :=by
  unfold chainTerm
  have E:∀i:Fin (Composition.single q H).length,(Composition.single q H).blocksFun i=q:=
    Composition.single_blocksFun H
  simp_rw [E]
  simp
  change f q ^ (Finset.univ:Finset (Fin 1)).card = f q
  simp

theorem chain_recursion_unique (f:ℕ→ℂ)
    (H:∀q:ℕ,1<q→chainSum f q=0)(q:ℕ)(P:0<q):
    f q=predicted (f 1) q :=by
  induction q using Nat.strong_induction_on with
  | ind q IH=>
    by_cases A:q=1
    · subst q;simp [predicted]
    · have B:1<q:=by omega
      let g:=predicted (f 1)
      have E:(∑s:Finset (Fin (q-1)),(chainTerm f (fromCut q s)-chainTerm g (fromCut q s)))=0:=by
        rw [sum_sub_distrib]
        change chainSum f q-chainSum g q=0
        rw [H q B,predicted_cancels (f 1) q B,sub_zero]
      let s0:=cutEquiv q (Composition.single q P)
      have R:(∑s:Finset (Fin (q-1)),(chainTerm f (fromCut q s)-chainTerm g (fromCut q s)))=
          chainTerm f (Composition.single q P)-chainTerm g (Composition.single q P):=by
        rw [sum_eq_single s0]
        · simp [s0,fromCut]
        · intro s _ K
          let b:=fromCut q s
          have C:b≠Composition.single q P:=by
            intro F
            apply K
            have T:=congrArg (cutEquiv q) F
            simpa [b,fromCut,s0] using T
          have T:∀i:Fin b.length,b.blocksFun i<q:=(Composition.ne_single_iff P).mp C
          have W:(∏i:Fin b.length,f (b.blocksFun i))=∏i:Fin b.length,g (b.blocksFun i):=by
            apply prod_congr rfl
            intro i _
            exact IH _ (T i) (b.blocks_pos (b.blocksFun_mem_blocks i))
          change chainTerm f b-chainTerm g b=0
          unfold chainTerm
          rw [W,sub_self]
        · simp
      rw [R,single_chain,single_chain] at E
      exact sub_eq_zero.mp E

#print axioms predicted_cancels
#print axioms chain_recursion_unique
end AdS5CFT4.SUSY.Ward.CoulombAll
