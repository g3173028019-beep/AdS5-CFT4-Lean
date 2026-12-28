import AdS5CFT4.SUSY.HahnSupergravityWave

/-! # Exact all-spin triangular branching for the twist-four exchange
Each even-spin collinear Gauss series has its actual 4d Taylor coefficients.
At fixed Taylor level n the finite spin sum is a two-step factorial
difference, with both parity-dependent endpoints treated explicitly. -/
open Finset Real
noncomputable section
namespace AdS5CFT4.SUSY.TwistFour
open PositiveBlock Hahn

def fac (n:ℕ):ℝ:=n.factorial
theorem fp (n:ℕ):0<fac n:=by unfold fac;positivity
theorem fs (n:ℕ):fac (n+1)=(n+1:ℝ)*fac n:=by unfold fac;rw [Nat.factorial_succ];push_cast;rfl
def head (l:ℕ):ℝ:=20*fac (l+3)^2/fac (2*l+6)
def entry (l j:ℕ):ℝ:=20*fac (l+j+3)^2*(2*l+7)/(fac (2*l+j+7)*fac j)
def carry (l j:ℕ):ℝ:=20*fac (l+j+3)^2/((2*((l:ℝ)+j)+6)*fac (2*l+j+5)*fac j)

theorem col_entry (l j:ℕ):head l*coeff (l+4:ℝ) j=entry l j:=by
  induction j with
  | zero=>unfold head entry;rw [coeff];simp only [add_zero,mul_one,show fac 0=1 from rfl]
          rw [show 2*l+7=2*l+6+1 by omega,fs (2*l+6)];push_cast;field_simp [(fp _).ne'];ring
  | succ j ih=>
    rw [coeff,mul_left_comm,ih];unfold entry step
    rw [show l+(j+1)+3=(l+j+3)+1 by omega,show 2*l+(j+1)+7=(2*l+j+7)+1 by omega,fs (l+j+3),fs (2*l+j+7),fs j]
    push_cast;field_simp [(fp _).ne'];ring

theorem end_zero (l:ℕ):entry l 0=carry l 0:=by
  unfold entry carry;simp only [add_zero,show fac 0=1 from rfl,mul_one,Nat.cast_zero]
  rw [show 2*l+7=(2*l+6)+1 by omega,fs (2*l+6),show 2*l+6=(2*l+5)+1 by omega,fs (2*l+5)]
  push_cast;field_simp [(fp _).ne'];ring
theorem end_one (l:ℕ):entry l 1=carry l 1:=by
  unfold entry carry;simp only [show fac 1=1 from rfl,mul_one,Nat.cast_one]
  rw [show 2*l+1+7=(2*l+1+5)+1+1 by omega,fs (2*l+1+5+1),fs (2*l+1+5)]
  push_cast;field_simp [(fp _).ne'];ring

theorem step_two (l j:ℕ):entry l (j+2)=carry l (j+2)-carry (l+2) j:=by
  unfold entry carry
  rw [show l+(j+2)+3=l+j+5 by omega,show l+2+j+3=l+j+5 by omega,
    show 2*l+(j+2)+5=2*l+j+7 by omega,show 2*(l+2)+j+5=2*l+j+7+1+1 by omega,
    show 2*l+(j+2)+7=2*l+j+7+1+1 by omega,show j+2=j+1+1 by omega]
  simp only [fs (2*l+j+7+1),fs (2*l+j+7),fs (j+1),fs j,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul]
  field_simp [(fp _).ne'];ring

def row (n i:ℕ):ℝ:=if 2*i≤n then entry (2*i) (n-2*i) else 0
def endRow (n i:ℕ):ℝ:=if 2*i≤n then carry (2*i) (n-2*i) else 0

theorem difference (n i:ℕ):row n i=endRow n i-endRow n (i+1):=by
  by_cases L:2*i≤n
  · by_cases H:2*(i+1)≤n
    · simp only [row,endRow,if_pos L,if_pos H]
      rw [show n-2*i=(n-2*(i+1))+2 by omega,step_two,show 2*i+2=2*(i+1) by omega]
    · simp only [row,endRow,if_pos L,if_neg H,sub_zero]
      rcases (show n-2*i=0 ∨ n-2*i=1 by omega) with e|e
      · rw [e,end_zero]
      · rw [e,end_one]
  · have H:¬2*(i+1)≤n:=by omega
    simp [row,endRow,L,H]

theorem total (n:ℕ):∑i∈range (n+1),row n i=carry 0 n:=by
  have T (j:ℕ):∑i∈range j,row n i=endRow n 0-endRow n j:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [sum_range_succ,ih,difference];ring
  rw [T];simp [endRow,show ¬2*(n+1)≤n by omega]

#print axioms total
end AdS5CFT4.SUSY.TwistFour
