import AdS5CFT4.SUSY.TwistSpatialKK
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Uniform Weyl holonomy of SU(3k), source §2.5.2 H2. The literal
KK signed zero condition for every integer harmonic and every
ordered color pair gives exactly a cyclic displacement by k, with
winding n=0 or n=1. Periodic order-three orbits correspond to the
three-factor color blocks, not a claim of quantum IR enhancement. -/
noncomputable section
open Matrix Real Complex BigOperators
namespace AdS5CFT4.SUSY.SpatialTwist
abbrev CIdx(k:ℕ):=Fin (3*k)
def uniformΘ(k:ℕ)(R:ℝ)(i:CIdx k):ℝ:=
 (3*(k:ℝ)-1-2*(i.val:ℝ))/(6*(k:ℝ)*R)
def uniformWt(k:ℕ)(n:ℤ)(i j:CIdx k):ℤ:=
 (j.val:ℤ)-(i.val:ℤ)+(k:ℤ)-3*(k:ℤ)*n
theorem weight_read{k:ℕ}{R:ℝ}(hk:0<k)(hR:0<R)(n:ℤ)(i j:CIdx k):
 uniformΘ k R i-uniformΘ k R j+1/(3*R)-(n:ℝ)/R=
 (uniformWt k n i j:ℝ)/(3*(k:ℝ)*R):=by
 unfold uniformΘ uniformWt
 have H:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
 push_cast
 field_simp [H,hR.ne'] <;>ring
theorem all_zero_links{k:ℕ}(hk:0<k)(n:ℤ)(i j:CIdx k):
 uniformWt k n i j=0 ↔
 (n=0 ∧ i.val=j.val+k)∨(n=1 ∧ j.val=i.val+2*k):=by
 constructor
 · intro E
   unfold uniformWt at E
   have Hk:(0:ℤ)<(3*(k:ℤ)):=by positivity
   have Hi:i.val<3*k:=i.isLt
   have Hj:j.val<3*k:=j.isLt
   have L:(-(2*(k:ℤ))<(j.val:ℤ)-(i.val:ℤ)+k):=by omega
   have U:((j.val:ℤ)-(i.val:ℤ)+k)<4*(k:ℤ):=by omega
   have N0:0≤n:=by
    by_contra! H
    have Hn:n≤ -1:=by omega
    have M:=mul_le_mul_of_nonneg_left Hn Hk.le
    linarith
   have N1:n≤1:=by
    by_contra! H
    have Hn:2≤n:=by omega
    have M:=mul_le_mul_of_nonneg_left Hn Hk.le
    linarith
   have F:n=0∨n=1:=by omega
   rcases F with rfl|rfl
   · left;constructor; rfl; omega
   · right;constructor; rfl; omega
 · rintro (⟨rfl,H⟩|⟨rfl,H⟩)<;>unfold uniformWt<;>omega
def link(k:ℕ)(i:CIdx k):CIdx k:=
 ⟨(i.val+k)%(3*k),Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
theorem link_location(k:ℕ)(i:CIdx k):
 (link k i).val=if i.val<2*k then i.val+k else i.val-2*k:=by
 have H0:=i.isLt
 change (i.val+k)%(3*k)=_
 split_ifs with H
 · rw [Nat.mod_eq_of_lt (by omega)]
 · have E:(i.val+k)=(i.val-2*k)+(3*k):=by omega
   rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
theorem link_injective(k:ℕ):Function.Injective (link k):=by
 intro i j H
 have Hi:=i.isLt
 have Hj:=j.isLt
 have E:=congrArg Fin.val H
 rw [link_location,link_location] at E
 ext
 split_ifs at E <;>omega
theorem link_order3(k:ℕ)(i:CIdx k):link k (link k (link k i))=i:=by
 have H0:=i.isLt
 ext
 simp only [link_location]
 split_ifs <;>omega
theorem no_short_orbit{k:ℕ}(hk:0<k)(i:CIdx k):link k i≠i:=by
 intro H
 have H0:=i.isLt
 have E:=congrArg Fin.val H
 rw [link_location] at E
 split_ifs at E<;>omega
/-- Exactly one allowed massless destination per source column:
the edge carries n=0 on the first two blocks and n=1 on the
last block. -/
def harmonic(k:ℕ)(j:CIdx k):ℤ:=if j.val<2*k then 0 else 1
theorem exact_link{k:ℕ}(hk:0<k)(j:CIdx k)(n:ℤ)(i:CIdx k):
 uniformWt k n i j=0 ↔ i=link k j ∧ n=harmonic k j:=by
 have Hi:=i.isLt
 have Hj:=j.isLt
 rw [all_zero_links hk]
 constructor
 · rintro (⟨H,N⟩|⟨H,N⟩)
   · have J:j.val<2*k:=by omega
     refine ⟨?_,?_⟩
     · ext;rw [link_location,if_pos J];exact N
     · simp [harmonic,J,H]
   · have J:¬j.val<2*k:=by omega
     refine ⟨?_,?_⟩
     · ext;rw [link_location,if_neg J];omega
     · simp [harmonic,J,H]
 · rintro ⟨rfl,rfl⟩
   rw [link_location,harmonic]
   split_ifs<;>omega
theorem one_edge_per_column{k:ℕ}(hk:0<k)(j:CIdx k):
 ∃!e:(CIdx k×ℤ),uniformWt k e.2 e.1 j=0:=by
 refine ⟨(link k j,harmonic k j),(exact_link hk j _ _).mpr ⟨rfl,rfl⟩,?_⟩
 intro e H
 rcases (exact_link hk j _ _).mp H with ⟨A,B⟩
 exact Prod.ext A B
#print axioms weight_read
#print axioms all_zero_links
#print axioms link_order3
#print axioms exact_link
#print axioms one_edge_per_column
end AdS5CFT4.SUSY.SpatialTwist
