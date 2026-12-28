import AdS5CFT4.Perturbative.XXXTwoLoopChargeOverlap

/-! Reduce the actual periodic commutator to finitely many relative
overlap offsets. Each negative offset is reanchored using the true
finite cyclic translation bijection; every neighboring index is
counted once, including wraps. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.TwoLoopOdd
open Finset

theorem sum_shift {L:ℕ}[NeZero L]{R:Type*}[AddCommMonoid R](F:ZMod L→R)(i:ZMod L):
    (∑j:ZMod L,F (i+j))=∑j:ZMod L,F j:=Equiv.sum_comp (Equiv.addLeft i) F

theorem bracket_sum {L:ℕ}[NeZero L]{R:Type*}[Ring R](A B:ZMod L→R):
    bracket (∑i,A i) (∑j,B j)=∑i:ZMod L,∑j:ZMod L,bracket (A i) (B j):=by
  unfold bracket
  simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun j i=>A i*B j)]

theorem relative_overlap {L a b:ℕ}[NeZero L]{R:Type*}[Ring R](N:a+b+1≤L)
    (A B:ZMod L→R)(H:∀i d,d∉overlapBand L a b→bracket (A i) (B (i+d))=0):
    bracket (∑i,A i) (∑j,B j)=
      ∑i:ZMod L,∑k∈range (a+b+1),bracket (A i) (B (i+((k:ZMod L)-(b:ZMod L)))):=by
  rw [bracket_sum]
  apply Finset.sum_congr rfl
  intro i _
  have E:=sum_shift (fun j:ZMod L=>bracket (A i) (B j)) i
  rw [←E]
  rw [←Finset.sum_subset (subset_univ (overlapBand L a b)) (fun d _ D=>H i d D)]
  rw [overlap_sum N]

theorem negative_reanchor {L:ℕ}[NeZero L]{R:Type*}[Ring R]
    (A B:ZMod L→R)(q:ZMod L):
    (∑i:ZMod L,bracket (A i) (B (i-q)))=∑i:ZMod L,bracket (A (i+q)) (B i):=by
  have E:=Equiv.sum_comp (Equiv.addRight q) (fun i:ZMod L=>bracket (A i) (B (i-q)))
  change (∑i:ZMod L,bracket (A (i+q)) (B (i+q-q)))=(∑i:ZMod L,bracket (A i) (B (i-q))) at E
  simpa only [add_sub_cancel_right] using E.symm

theorem P_odd_outside {L:ℕ}(i d:ZMod L)(D:d∉overlapBand L 1 2):
    bracket (globalP i) (oddPair globalP (i+d))=0:=by
  have A:Commute (globalP i) (globalP (i+d)):=by
    simpa using outside_band_commute i d D (r:=0) (s:=0) (by decide) (by decide)
  have B:Commute (globalP i) (globalP (i+d+1)):=by
    simpa using outside_band_commute i d D (r:=0) (s:=1) (by decide) (by decide)
  have C:= (B.mul_right A).sub_right (A.mul_right B)
  exact sub_eq_zero.mpr C.eq

theorem P_triple_outside {L:ℕ}(i d:ZMod L)(D:d∉overlapBand L 1 3):
    bracket (globalP i) (oddTriple globalP (i+d))=0:=by
  have A:Commute (globalP i) (globalP (i+d)):=by
    simpa using outside_band_commute i d D (r:=0) (s:=0) (by decide) (by decide)
  have B:Commute (globalP i) (globalP (i+d+1)):=by
    simpa using outside_band_commute i d D (r:=0) (s:=1) (by decide) (by decide)
  have C:Commute (globalP i) (globalP (i+d+2)):=by
    simpa using outside_band_commute i d D (r:=0) (s:=2) (by decide) (by decide)
  exact sub_eq_zero.mpr (((C.mul_right B).mul_right A).sub_right ((A.mul_right B).mul_right C)).eq

theorem sym_odd_outside {L:ℕ}(i d:ZMod L)(D:d∉overlapBand L 2 2):
    bracket (symPair globalP i) (oddPair globalP (i+d))=0:=by
  have A:Commute (globalP i) (globalP (i+d)):=by
    simpa using outside_band_commute i d D (r:=0) (s:=0) (by decide) (by decide)
  have B:Commute (globalP i) (globalP (i+d+1)):=by
    simpa using outside_band_commute i d D (r:=0) (s:=1) (by decide) (by decide)
  have C:Commute (globalP (i+1)) (globalP (i+d)):=by
    simpa using outside_band_commute i d D (r:=1) (s:=0) (by decide) (by decide)
  have E:Commute (globalP (i+1)) (globalP (i+d+1)):=by
    simpa using outside_band_commute i d D (r:=1) (s:=1) (by decide) (by decide)
  have U:Commute (symPair globalP i) (globalP (i+d)):=
    (A.mul_left C).add_left (C.mul_left A)
  have V:Commute (symPair globalP i) (globalP (i+d+1)):=
    (B.mul_left E).add_left (E.mul_left B)
  exact sub_eq_zero.mpr ((V.mul_right U).sub_right (U.mul_right V)).eq

#print axioms relative_overlap
#print axioms P_triple_outside
#print axioms sym_odd_outside
end AdS5CFT4.Perturbative.XXX.TwoLoopOdd
