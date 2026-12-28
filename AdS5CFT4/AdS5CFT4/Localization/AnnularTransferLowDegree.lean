import AdS5CFT4.Localization.AnnularTransferPlanar
import AdS5CFT4.Localization.AnnularCubicEdge

/-! The first two trace transfer coefficients, and the cubic
finite-rank nonplanar sector. Their exact separation by chaos weight
is visible at finite N, not merely in the large rank limit. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.AnnularTransfer
open Annular

theorem cross_one(n:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    crossMoment (n+1) 1 1 r c=r:=by
  rw [edge_strip _ _ _ _ _ HR R (by omega)]
  simp only [sum_range_one,Nat.add_zero,Nat.add_sub_cancel]
  unfold weighted
  rw [entry_one_step,←sq,up_sq]
  push_cast
  rw [div_self (by positivity)]
  simp

theorem cross_two(n:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    crossMoment (n+2) 2 2 r c=2*r^2:=by
  rw [edge_strip _ _ _ _ _ HR R (by omega)]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,Nat.add_sub_cancel]
  unfold weighted
  rw [entry_two_step,entry_band (n+2) 2 n (n+2+1) (Or.inl (by omega)),zero_mul,zero_mul,
      show n+2=n+1+1 by omega,entry_two_one,zero_mul,zero_mul]
  -- Keep the rank n+2 and the remaining displacement two.
  have E:entry (n+1+1) 2 (n+1) (n+1+1+1)=up (n+1+1) (n+1)*up (n+1+1) (n+1+1):=by
    exact entry_two_step _ _
  rw [E]
  simp only [show n+1+1-n=2 by omega,show n+1+1+1-(n+1)=2 by omega]
  rw [show up (n+1+1) n*up (n+1+1) (n+1)*(up (n+1+1) n*up (n+1+1) (n+1))=
    (up (n+1+1) n)^2*(up (n+1+1) (n+1))^2 by ring,
    show up (n+1+1) (n+1)*up (n+1+1) (n+1+1)*(up (n+1+1) (n+1)*up (n+1+1) (n+1+1))=
    (up (n+1+1) (n+1))^2*(up (n+1+1) (n+1+1))^2 by ring]
  simp_rw [up_sq]
  push_cast
  field_simp <;> ring

theorem cross_cubic(n:ℕ)(r c:ℝ)(HR:r^2+c^2=1)(R:r≠0):
    crossMoment (n+3) 3 3 r c=9*r+(3+3/(n+3:ℝ)^2)*r^3:=by
  rw [edge_strip _ _ _ _ _ HR R (by omega)]
  simp only [Nat.add_sub_cancel,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  have E(i j:ℕ):weighted (n+3) 3 3 i j r=crossing (n+3) 3 3 i j*r^(j-i):=by
    unfold weighted crossing
    rw [entry_symm (n+3) 3 j i]
  simp_rw [E]
  rw [three_cross_three (n+3) n,three_cross_band (n+3) n (n+3+1) (by omega),
    three_cross_band (n+3) n (n+3+2) (by omega)]
  have K(i j:ℕ)(H:i+3=j):crossing (n+3) 3 3 i j=
      ((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3)/((n+3:ℕ):ℝ)^3:=by rw [←H,three_cross_three]
  have J:crossing (n+3) 3 3 (n+2) (n+3)=9:=by
    rw [←show n+3-1=n+2 by omega,three_cross_edge _ (by omega)]
  rw [←show (n+1)+2=n+3 by omega,three_cross_two,
      K _ _ (by omega : n+1+3=n+3+1),
      three_cross_band _ _ _ (by omega : n+1+3<n+3+2),J,
      ←show (n+2)+2=n+3+1 by omega,three_cross_two,
      K _ _ (by omega : n+2+3=n+3+2)]
  simp only [zero_mul,zero_add,add_zero]
  rw [show n+3-n=3 by omega,show n+3+1-(n+1)=3 by omega,
      show n+3-(n+2)=1 by omega,show n+3+2-(n+2)=3 by omega]
  push_cast
  field_simp <;> ring

#print axioms cross_one
#print axioms cross_two
#print axioms cross_cubic
end AdS5CFT4.Localization.AnnularTransfer
