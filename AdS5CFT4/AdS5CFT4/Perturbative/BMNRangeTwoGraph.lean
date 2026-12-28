import AdS5CFT4.Perturbative.BMNTwoLoopTrace

/-! # Exact contact correction to the square of the one-loop relative Laplacian

On long cyclic traces the two-loop operator is not just the bulk square.
The lost range-two bonds give rank-one differences at both collision
boundaries. This is an operator identity on arbitrary data at finite J. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.TwoLoop
open Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {A : Type*} [CommRing A]

def edge (k J : ℕ) (f : ℕ→A) (r : ℕ) :=
 (if k≤r then f r-f (r-k) else 0)+(if r+k≤J then f r-f (r+k) else 0)

def contact (J : ℕ) (f : ℕ→A) (r : ℕ) :=
 (if r=0 then f 0-f 1 else 0)+(if r=1 then f 1-f 0 else 0)+
 (if r=J then f J-f (J-1) else 0)+(if r+1=J then f (J-1)-f J else 0)

theorem old_edge (J r : ℕ) (f : ℕ→A) : pathH J f r=2*edge 1 J f r :=by
  unfold pathH edge;split_ifs <;>first | omega | ring

theorem range_two_identity {J r : ℕ} (long : 3≤J) (bounded : r≤J) (f : ℕ→A) :
    edge 2 J f r-4*edge 1 J f r= -(edge 1 J (edge 1 J f) r)-contact J f r :=by
  have lo (h : 2≤r) : r-1+1=r ∧ r-1-1=r-2 :=by omega
  have mid (h : 2≤r) : r+1-1=r ∧ (r+1)+1=r+2 :=by omega
  by_cases e0 : r=0
  · subst r;unfold edge contact
    simp (disch:=omega) only [if_true,if_false,if_pos,if_neg,Nat.zero_add,Nat.reduceAdd,Nat.reduceSub,add_zero,zero_add,neg_zero,zero_sub];ring
  by_cases e1 : r=1
  · subst r;unfold edge contact
    simp (disch:=omega) only [if_true,if_false,if_pos,if_neg,Nat.reduceAdd,Nat.reduceSub,add_zero,zero_add,neg_zero,zero_sub];ring
  have hr : 2≤r:=by omega
  have ar : r-1+1=r:= (lo hr).1
  have br : r-1-1=r-2:= (lo hr).2
  have cr : r+1-1=r:= (mid hr).1
  have dr : (r+1)+1=r+2:= (mid hr).2
  by_cases last : r=J
  · subst J;unfold edge contact
    simp (disch:=omega) only [if_true,if_false,if_pos,if_neg,ar,br,cr,dr,add_zero,zero_add,neg_zero,zero_sub];ring
  by_cases prelast : r+1=J
  · subst J;unfold edge contact
    simp (disch:=omega) only [if_true,if_false,if_pos,if_neg,ar,br,cr,dr,add_zero,zero_add,neg_zero,zero_sub];ring
  · unfold edge contact
    simp (disch:=omega) only [if_true,if_false,if_pos,if_neg,ar,br,cr,dr,add_zero,zero_add,neg_zero,zero_sub];ring

def twoRow (J : ℕ) (f : ℕ→A) (r : ℕ) :=4*edge 2 J f r-16*edge 1 J f r
theorem bulk_plus_contact {J r : ℕ} (long : 3≤J) (bounded : r≤J) (f : ℕ→A) :
    twoRow J f r= -4*edge 1 J (edge 1 J f) r-4*contact J f r :=by
  unfold twoRow;linear_combination 4*range_two_identity long bounded f

theorem actual_two_loop {ι : Type*} [Fintype ι] [DecidableEq ι] {J r : ℕ} (h : r≤J) :
    (d4 (twoWord r (J-r)) : Pol ι ℂ)=twoRow J (fun a=>two a (J-a)) r :=by
  let v : ℕ→Pol ι ℂ:=fun a=>two a (J-a)
  have e : rangeTwo (obs (ι:=ι) (R:=ℂ)) (twoWord r (J-r))=2*edge 2 J v r :=by
    rw [gauge_range2];unfold edge
    simp only [show (2≤J-r)↔r+2≤J by omega]
    rw [two_flip (J-r-2) (r+2),show J-r-2=J-(r+2) by omega]
    by_cases left : 2≤r
    · simp [v,left,show J-(r-2)=J-r+2 by omega]
    · simp [v,left]
  rw [d4,e,path_frame _ _ h,old_edge,twoRow]
  change 2 • (2*edge 2 J v r)-8 • (2*edge 1 J v r)=_
  change 2 • (2*edge 2 J v r)-8 • (2*edge 1 J v r)=4*edge 2 J v r-16*edge 1 J v r
  simp [nsmul_eq_mul];ring

end AdS5CFT4.Perturbative.BMN.TwoLoop
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.range_two_identity
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.actual_two_loop
