import AdS5CFT4.SUSY.TwistFourTelescope
import AdS5CFT4.SUSY.PositiveGaussKernels

/-! # Genuine twist-two currents in the free four-dimensional scalar OPE
B(l,j) is the jth Taylor coefficient of z^(−l−1) k_(2l+2)/A_l,
not a fitted spectrum. A positive exact two-spin telescope sums each
power of the crossing-symmetric Wick contraction. -/
open Finset Real
noncomputable section
namespace AdS5CFT4.SUSY.FreeCurrents
open PositiveBlock TwistFour

def B (l j:ℕ):=fac (l+j)^2/(fac j*fac (2*l+j+1))
def A (l:ℕ):=fac (2*l+1)/fac l^2
def weight (l:ℕ):=2*(2*l+1:ℝ)/A l
def val (l j:ℕ):=2*(2*l+1:ℝ)*B l j
def carry (l j:ℕ):ℝ:=if l+j=0 then 2 else (2*l+j:ℝ)*(2*l+j+1)/(l+j)*B l j

theorem Bpos (l j:ℕ):0<B l j:=by unfold B fac;positivity
theorem Apos (l:ℕ):0<A l:=by unfold A fac;positivity
theorem apos (l:ℕ):0<weight l:=div_pos (by positivity) (Apos l)

theorem step_j (l j:ℕ):B l (j+1)=B l j*((l+j+1:ℝ)^2/((j+1)*(2*l+j+2))):=by
  unfold B;rw [show l+(j+1)=l+j+1 by omega,show 2*l+(j+1)+1=(2*l+j+1)+1 by omega]
  rw [fs (l+j),fs (2*l+j+1),fs j];push_cast
  field_simp [(fp _).ne'] <;>ring

theorem coefficient (l j:ℕ):coeff ((l:ℝ)+1) j=A l*B l j:=by
  induction j with
  | zero=>simp [coeff,A,B,show fac 0=1 from rfl];field_simp [(fp _).ne']
  | succ j ih=>rw [coeff,ih,step_j];unfold step
               ring_nf

theorem entry (l j:ℕ):weight l*coeff ((l:ℝ)+1) j=val l j:=by
  rw [coefficient];unfold weight val;field_simp [(Apos _).ne']

theorem left_ratio (l j:ℕ):
    B (l+1) j=B l j*(l+j+1:ℝ)^2/((2*l+j+2)*(2*l+j+3)):=by
  unfold B;rw [show l+1+j=l+j+1 by omega,show 2*(l+1)+j+1=2*l+j+1+1+1 by omega]
  rw [fs (l+j),fs (2*l+j+1+1),fs (2*l+j+1)];push_cast;field_simp [(fp _).ne'] <;>ring

theorem shift_one (l j:ℕ):
    B (l+1) j=B l (j+1)*(j+1:ℝ)/(2*l+j+3):=by
  unfold B;rw [show l+1+j=l+(j+1) by omega,show 2*(l+1)+j+1=2*l+(j+1)+1+1 by omega,fs (2*l+(j+1)+1),fs j]
  push_cast;field_simp [(fp _).ne'] <;>ring

theorem shift_two (l j:ℕ):
    B (l+2) j=B l (j+2)*((j+1:ℝ)*(j+2))/((2*l+j+4)*(2*l+j+5)):=by
  rw [show l+2=l+1+1 by omega,shift_one (l+1) j,shift_one l (j+1)]
  push_cast;field_simp <;>ring

theorem slide (l j:ℕ):val l (j+2)=carry l (j+2)-carry (l+2) j:=by
  simp only [val,carry,if_neg (show l+(j+2)≠0 by omega),if_neg (show l+2+j≠0 by omega),shift_two]
  push_cast;field_simp <;>ring

theorem end0 (l:ℕ):val l 0=carry l 0:=by
  cases l with
  | zero=>norm_num [val,carry,B,fac]
  | succ l=>simp [val,carry];field_simp <;>ring <;>simp

theorem end1 (l:ℕ):val l 1=carry l 1:=by simp [val,carry];field_simp <;>ring <;>simp

def band (n i:ℕ):=if 2*i≤n then val (2*i) (n-2*i) else 0
def endpoint (n i:ℕ):=if 2*i≤n then carry (2*i) (n-2*i) else 0

theorem adjacent (n i:ℕ):band n i=endpoint n i-endpoint n (i+1):=by
  by_cases d:2*i≤n
  · by_cases e:2*(i+1)≤n
    · simp only [band,endpoint,if_pos d,if_pos e]
      rw [show n-2*i=(n-2*(i+1))+2 by omega,slide,show 2*i+2=2*(i+1) by omega]
    · simp only [band,endpoint,if_pos d,if_neg e,sub_zero]
      rcases (show n-2*i=0 ∨ n-2*i=1 by omega) with k|k
      · rw [k,end0]
      · rw [k,end1]
  · simp [band,endpoint,d,show ¬2*(i+1)≤n by omega]

theorem first_row (j:ℕ):carry 0 j=if j=0 then 2 else 1:=by
  by_cases H:j=0
  · simp [carry,H]
  · simp [carry,H,B,fs j]
    field_simp [(fp j).ne',Nat.cast_ne_zero.mpr H] <;>ring

theorem row (n:ℕ):∑i∈range (n+1),band n i=if n=0 then 2 else 1:=by
  have T (j:ℕ):∑i∈range j,band n i=endpoint n 0-endpoint n j:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [sum_range_succ,ih,adjacent];ring
  rw [T];simp [endpoint,show ¬2*(n+1)≤n by omega,first_row]

#print axioms coefficient
#print axioms row
end AdS5CFT4.SUSY.FreeCurrents
