import AdS5CFT4.Perturbative.XXXTwoLoopChargePeriodic

/-! The actual reversal of the periodic spin coordinates conjugates
a bond into the oppositely located adjacent bond. Consequently both
BKS U₂ and the genuine two-loop correction U₄ are parity odd,
including the periodic seam. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.TwoLoopOdd
open Finset

def reflectState {L:ℕ}(s:State L):State L:=fun j=>s (-j)
def parity(L:ℕ):Op L where
  toFun f:=fun s=>f (reflectState s)
  map_add' f g:=rfl
  map_smul' a f:=rfl

theorem actual_reflect_swap {L:ℕ}(i:ZMod L)(s:State L):
    globalSwap i (reflectState s)=reflectState (globalSwap (-i-1) s):=by
  funext z
  unfold globalSwap reflectState
  simp only [Function.comp_apply]
  have H:=swap_injective_lift (f:=fun x:ZMod L=> -x)
    (fun _ _ E=>neg_injective E) i (i+1) z
  rw [←H,show -(i+1)= -i-1 by ring,
    show -i-1+1= -i by ring,Equiv.swap_comm (-i) (-i-1)]

theorem actual_parity_bond {L:ℕ}(i:ZMod L):
    parity L*globalP i=globalP (-i-1)*parity L:=by
  apply LinearMap.ext
  intro f
  funext s
  change f (globalSwap i (reflectState s))=f (reflectState (globalSwap (-i-1) s))
  rw [actual_reflect_swap]

theorem actual_parity_involutive(L:ℕ):parity L*parity L=1:=by
  apply LinearMap.ext
  intro f
  funext s
  change f (reflectState (reflectState s))=f s
  congr 1
  funext i;unfold reflectState;rw [neg_neg]

theorem parity_word2 {L:ℕ}(i j:ZMod L):
    parity L*(globalP i*globalP j)=
      (globalP (-i-1)*globalP (-j-1))*parity L:=by
  rw [←mul_assoc,actual_parity_bond,mul_assoc,actual_parity_bond,←mul_assoc]

theorem parity_word3 {L:ℕ}(i j k:ZMod L):
    parity L*(globalP i*globalP j*globalP k)=
      (globalP (-i-1)*globalP (-j-1)*globalP (-k-1))*parity L:=by
  rw [←mul_assoc,parity_word2,mul_assoc,actual_parity_bond,←mul_assoc]

theorem actual_pair_odd {L:ℕ}(i:ZMod L):
    parity L*oddPair globalP i= -(oddPair globalP (-i-2))*parity L:=by
  unfold oddPair
  rw [mul_sub,parity_word2,parity_word2]
  rw [show -(i+1)-1= -i-2 by ring,show -i-2+1= -i-1 by ring]
  rw [neg_sub,sub_mul]

theorem actual_triple_odd {L:ℕ}(i:ZMod L):
    parity L*oddTriple globalP i= -(oddTriple globalP (-i-3))*parity L:=by
  unfold oddTriple
  rw [mul_sub,parity_word3,parity_word3]
  rw [show -(i+2)-1= -i-3 by ring,show -(i+1)-1= -i-3+1 by ring,
    show -i-3+2= -i-1 by ring]
  rw [neg_sub,sub_mul]

theorem reflected_sum {L:ℕ}[NeZero L]{R:Type*}[AddCommMonoid R]
    (F:ZMod L→R)(q:ZMod L):
    (∑i:ZMod L,F (-i-q))=∑i:ZMod L,F i:=by
  have E:=Equiv.sum_comp ((Equiv.neg (ZMod L)).trans (Equiv.addRight (-q))) F
  change (∑i:ZMod L,F (-i+(-q)))=∑i:ZMod L,F i at E
  simpa only [sub_eq_add_neg] using E

private theorem parity_cancel {R:Type*}[Ring R](a b c:R):a*(-b*c)+a*b*c=0:=by
  rw [neg_mul,mul_neg,←mul_assoc,neg_add_cancel]

theorem actual_U2_parity(L:ℕ)[NeZero L]:
    parity L*U2 L+U2 L*parity L=0:=by
  have H:parity L*oSum L= -(oSum L)*parity L:=by
    unfold oSum
    rw [Finset.mul_sum]
    simp_rw [actual_pair_odd]
    rw [←Finset.sum_mul,Finset.sum_neg_distrib,reflected_sum]
  unfold U2
  have N:Commute (parity L) (4:Op L):=(Nat.cast_commute 4 (parity L)).symm
  rw [←mul_assoc,N.eq,mul_assoc,H]
  exact parity_cancel (4:Op L) (oSum L) (parity L)

theorem actual_U4_parity(L:ℕ)[NeZero L]:
    parity L*U4 L+U4 L*parity L=0:=by
  have H:parity L*tSum L= -(tSum L)*parity L:=by
    unfold tSum
    rw [Finset.mul_sum]
    simp_rw [actual_triple_odd]
    rw [←Finset.sum_mul,Finset.sum_neg_distrib,reflected_sum]
  unfold U4
  have N:Commute (parity L) (8:Op L):=(Nat.cast_commute 8 (parity L)).symm
  rw [←mul_assoc,N.eq,mul_assoc,H]
  exact parity_cancel (8:Op L) (tSum L) (parity L)

#print axioms actual_parity_bond
#print axioms actual_U2_parity
#print axioms actual_U4_parity
end AdS5CFT4.Perturbative.XXX.TwoLoopOdd
