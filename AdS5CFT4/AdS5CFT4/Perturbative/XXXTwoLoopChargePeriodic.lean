import AdS5CFT4.Perturbative.XXXTwoLoopChargeSum
import AdS5CFT4.Perturbative.XXXTwoLoopChargeLift
import Mathlib.Tactic.NoncommRing

/-! Actual arbitrary finite periodic XXX parity-odd perturbation
at two loops. Reanchor each genuine commutator overlap, use the
five-site binary telescope on every translated patch, and sum
the resulting cyclic total differences. L≥5 guarantees that the
five-site support is injective and relative offsets are distinct. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.TwoLoopOdd
open Finset

def pSum(L:ℕ)[NeZero L]:Op L:=∑i:ZMod L,globalP i
def sSum(L:ℕ)[NeZero L]:Op L:=∑i:ZMod L,symPair globalP i
def oSum(L:ℕ)[NeZero L]:Op L:=∑i:ZMod L,oddPair globalP i
def tSum(L:ℕ)[NeZero L]:Op L:=∑i:ZMod L,oddTriple globalP i

theorem actual_reanchor_one {L:ℕ}[NeZero L](N:5≤L):
    bracket (pSum L) (oSum L)=∑i:ZMod L,localK1 (fun j:ℕ=>globalP (i+(j:ZMod L))):=by
  unfold pSum oSum
  rw [relative_overlap (a:=1) (b:=2) (by omega) globalP (oddPair globalP) P_odd_outside]
  norm_num [Finset.sum_range_succ,Finset.sum_add_distrib]
  simp only [←sub_eq_add_neg]
  -- Reindex each negative offset by the actual cyclic shift.
  rw [negative_reanchor globalP (oddPair globalP) (2:ZMod L),
      negative_reanchor globalP (oddPair globalP) (1:ZMod L)]
  simp [localK1,oddPair,Finset.sum_add_distrib,add_assoc,one_add_one_eq_two]

theorem actual_reanchor_two {L:ℕ}[NeZero L](N:5≤L):
    bracket (sSum L) (oSum L)+2*bracket (pSum L) (tSum L)=
      ∑i:ZMod L,localK2 (fun j:ℕ=>globalP (i+(j:ZMod L))):=by
  unfold pSum sSum oSum tSum
  rw [relative_overlap (a:=2) (b:=2) (by omega) (symPair globalP) (oddPair globalP) sym_odd_outside,
      relative_overlap (a:=1) (b:=3) (by omega) globalP (oddTriple globalP) P_triple_outside]
  norm_num [Finset.sum_range_succ,Finset.sum_add_distrib]
  simp only [←sub_eq_add_neg]
  rw [negative_reanchor (symPair globalP) (oddPair globalP) (2:ZMod L),
      negative_reanchor (symPair globalP) (oddPair globalP) (1:ZMod L),
      negative_reanchor globalP (oddTriple globalP) (3:ZMod L),
      negative_reanchor globalP (oddTriple globalP) (2:ZMod L),
      negative_reanchor globalP (oddTriple globalP) (1:ZMod L)]
  simp [localK2,oddPair,oddTriple,symPair,Finset.sum_add_distrib,add_assoc,one_add_one_eq_two,
    show (2:ZMod L)+1=3 by norm_num,show (1:ZMod L)+2=3 by norm_num]
  rw [←Finset.mul_sum]
  simp only [Finset.sum_add_distrib]

theorem actual_periodic_first {L:ℕ}[NeZero L](N:5≤L):
    bracket (pSum L) (oSum L)=0:=by
  rw [actual_reanchor_one N]
  simp_rw [actual_lift_one N]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  rw [show (∑i:ZMod L,globalP (i+1))=∑i:ZMod L,globalP i
    from Equiv.sum_comp (Equiv.addRight (1:ZMod L)) globalP]
  simp

theorem actual_periodic_second {L:ℕ}[NeZero L](N:5≤L):
    bracket (sSum L) (oSum L)+2*bracket (pSum L) (tSum L)=0:=by
  rw [actual_reanchor_two N]
  simp_rw [actual_lift_two N]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  rw [show (∑i:ZMod L,globalP (i+2))=∑i:ZMod L,globalP i
    from Equiv.sum_comp (Equiv.addRight (2:ZMod L)) globalP]
  simp

-- BKS Eq.(8.2),(8.3),(8.5), omitting planar powers of N.
def D2(L:ℕ)[NeZero L]:Op L:=2*((L:Op L)-pSum L)
def D4(L:ℕ)[NeZero L]:Op L:=2*(-4*(L:Op L)+6*pSum L-sSum L)
def U2(L:ℕ)[NeZero L]:Op L:=4*oSum L
def U4(L:ℕ)[NeZero L]:Op L:=8*tSum L

theorem generic_BKS_expand {R:Type*}[Ring R](l p s o t:R):
    bracket (2*(-4*l+6*p-s)) (4*o)+bracket (2*(l-p)) (8*t)=
    8*(-4*bracket l o+6*bracket p o-(bracket s o+2*bracket p t)+2*bracket l t):=by
  unfold bracket
  noncomm_ring

theorem actual_BKS_two_loop {L:ℕ}[NeZero L](N:5≤L):
    bracket (D4 L) (U2 L)+bracket (D2 L) (U4 L)=0:=by
  have A:bracket (L:Op L) (oSum L)=0:=sub_eq_zero.mpr (Nat.cast_commute L (oSum L)).eq
  have B:bracket (L:Op L) (tSum L)=0:=sub_eq_zero.mpr (Nat.cast_commute L (tSum L)).eq
  unfold D2 D4 U2 U4
  rw [generic_BKS_expand,A,B,actual_periodic_first N,actual_periodic_second N]
  simp

#print axioms actual_periodic_first
#print axioms actual_periodic_second
#print axioms actual_BKS_two_loop
end AdS5CFT4.Perturbative.XXX.TwoLoopOdd
