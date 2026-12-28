import AdS5CFT4.Perturbative.SL2OccupationMatrix
import Mathlib.Data.ZMod.Basic

/-! Actual planar noncompact SL(2) two-derivative occupation rows
from the literal integrated light-ray harmonic density. Represent
each divided-derivative configuration by an unordered pair of
cyclic sites (coincident sites are allowed). The following bond
action uses exactly these local matrix entries. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.TwoCoordinate
open Finset
open AdS5CFT4.Perturbative.SL2
set_option backward.isDefEq.respectTransparency false

theorem actual_density_one:
    occupation 1=!![(1:ℝ),-1;-1,1]:=by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [occupation,h,harmonic]

theorem actual_density_two:
    occupation 2=!![(3/2:ℝ),-1,-1/2;-1,2,-1;-1/2,-1,3/2]:=by
  ext i j;fin_cases i <;> fin_cases j <;> norm_num [occupation,h,harmonic]

abbrev Wave(L:ℕ):=ZMod L→ZMod L→ℝ
def bondRow {L:ℕ}(ψ:Wave L)(s i j:ZMod L):ℝ:=
  if i=j then
    (if i=s then (3/2:ℝ)*ψ i i-ψ i (s+1)-ψ (s+1) (s+1)/2 else 0)+
    (if i=s+1 then (3/2:ℝ)*ψ i i-ψ s i-ψ s s/2 else 0)
  else
    (if i=s then ψ i j-ψ (s+1) j else 0)+
    (if i=s+1 then ψ i j-ψ s j else 0)+
    (if j=s then ψ i j-ψ i (s+1) else 0)+
    (if j=s+1 then ψ i j-ψ i s else 0)

theorem successor_ne {L:ℕ}(N:2<L)(s:ZMod L):s+1≠s:=by
  intro E
  have T:(1:ZMod L)=0:=by simpa only [add_eq_left] using E
  have V:(1:ZMod L).val=1:=ZMod.val_one'' (by omega)
  rw [T,ZMod.val_zero] at V
  omega

/-- A link with two derivatives on its first site, measured in the
local divided-occupation coordinates (2,0),(1,1),(0,2). -/
theorem double_left {L:ℕ}(N:2<L)(ψ:Wave L)(s:ZMod L):
    bondRow ψ s s s=h 2 2 2*ψ s s+h 2 2 1*ψ s (s+1)+h 2 2 0*ψ (s+1) (s+1):=by
  have E:=successor_ne N s
  simp [bondRow,E,E.symm,h,harmonic] <;>ring

theorem double_right {L:ℕ}(N:2<L)(ψ:Wave L)(s:ZMod L):
    bondRow ψ s (s+1) (s+1)=h 2 0 0*ψ (s+1) (s+1)+h 2 0 1*ψ s (s+1)+h 2 0 2*ψ s s:=by
  have E:=successor_ne N s
  simp [bondRow,E,E.symm,h,harmonic] <;>ring

theorem adjacent_row {L:ℕ}(N:2<L)(ψ:Wave L)(s:ZMod L):
    bondRow ψ s s (s+1)=h 2 1 1*ψ s (s+1)+h 2 1 2*ψ s s+h 2 1 0*ψ (s+1) (s+1):=by
  have E:=successor_ne N s
  simp [bondRow,E,E.symm,h,harmonic] <;>ring

theorem one_on_link {L:ℕ}(N:2<L)(ψ:Wave L)(s j:ZMod L)(J:j≠s)(K:j≠s+1):
    bondRow ψ s s j=h 1 1 1*ψ s j+h 1 1 0*ψ (s+1) j:=by
  have E:=successor_ne N s
  simp [bondRow,E,E.symm,J,J.symm,K,h,harmonic] <;>ring

theorem no_on_link {L:ℕ}(ψ:Wave L)(s i j:ZMod L)
    (I:i≠s)(I1:i≠s+1)(J:j≠s)(J1:j≠s+1):
    bondRow ψ s i j=0:=by
  unfold bondRow;split <;> simp [I,I1,J,J1]

def periodicAction {L:ℕ}[NeZero L](ψ:Wave L)(i j:ZMod L):ℝ:=∑s:ZMod L,bondRow ψ s i j

theorem link_index {L:ℕ}(i s:ZMod L):i=s+1 ↔ s=i-1:=by
  constructor <;> intro E
  · rw [E];abel
  · rw [E];abel

theorem periodic_double_row {L:ℕ}[NeZero L](ψ:Wave L)(i:ZMod L):
    periodicAction ψ i i=3*ψ i i-ψ i (i+1)-ψ (i-1) i-
      (ψ (i+1) (i+1)+ψ (i-1) (i-1))/2:=by
  have X:∀s:ZMod L,bondRow ψ s i i=
    (if s=i then (3/2:ℝ)*ψ i i-ψ i (s+1)-ψ (s+1) (s+1)/2 else 0)+
    (if s=i-1 then (3/2:ℝ)*ψ i i-ψ s i-ψ s s/2 else 0):=by
      intro s;rw [bondRow,if_pos rfl];simp only [link_index,eq_comm (a:=i) (b:=s)]
  unfold periodicAction
  simp_rw [X,sum_add_distrib]
  simp <;> ring

theorem periodic_distinct_row {L:ℕ}[NeZero L](ψ:Wave L)(i j:ZMod L)(E:i≠j):
    periodicAction ψ i j=4*ψ i j-ψ (i+1) j-ψ (i-1) j-ψ i (j+1)-ψ i (j-1):=by
  unfold periodicAction
  simp_rw [bondRow,if_neg E,link_index,eq_comm (a:=i),eq_comm (a:=j),sum_add_distrib]
  simp
  ring

#print axioms actual_density_two
#print axioms adjacent_row
#print axioms periodic_double_row
#print axioms periodic_distinct_row
end AdS5CFT4.Perturbative.SL2.TwoCoordinate
