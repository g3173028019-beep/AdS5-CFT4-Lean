import AdS5CFT4.SUSY.FreeCurrentRows
import Mathlib.Analysis.PSeries

/-! The zero-balanced equal-weight Gauss series has a universal
harmonic coefficient plus an absolutely summable remainder.
All integer h=l+1 are covered by the actual factorial
coefficients B(l,n) already verified from the seed recurrence,
not by assuming the hypergeometric boundary asymptotic. -/
noncomputable section
namespace AdS5CFT4.SUSY.ZeroBalanced
open FreeCurrents TwistFour

def ratio (l n:ℕ):ℝ:=(l+n+1:ℝ)^2/((2*l+n+2)*(2*l+n+3))
def remCoeff(l n:ℕ):ℝ:=1/(n+1:ℝ)-B l n
def errBound(l:ℕ):ℝ:=4*((l:ℝ)+1)^3
def ratioBound(l:ℕ):ℝ:=3*(l:ℝ)^2+10*l+8

lemma bzero(n:ℕ):B 0 n=1/(n+1:ℝ):=by
 unfold B
 simp only [zero_add,mul_zero]
 rw [fs n]
 field_simp [(fp n).ne']

lemma ratio_pos(l n:ℕ):0<ratio l n:=by unfold ratio;positivity
lemma ratio_le_one(l n:ℕ):ratio l n≤1:=by
 unfold ratio
 rw [div_le_iff₀ (by positivity)]
 have L:0≤(l:ℝ):=by positivity
 have N:0≤(n:ℝ):=by positivity
 nlinarith [sq_nonneg (l:ℝ),mul_nonneg L N]

lemma ratio_rem_bound(l n:ℕ):
 1-ratio l n≤ratioBound l/(n+1:ℝ):=by
 let L:ℝ:=l
 let N:ℝ:=n
 have l0:0≤L:=by unfold L;positivity
 have n0:0≤N:=by unfold N;positivity
 have d0:0<(2*L+N+2)*(2*L+N+3):=by positivity
 have p0:0<N+1:=by positivity
 have C:0≤3*L^2+10*L+8:=by positivity
 have H1:N+1≤2*L+N+2:=by linarith
 have H2:N+1≤2*L+N+3:=by linarith
 have D:(N+1)^2≤(2*L+N+2)*(2*L+N+3):=by
  rw [pow_two]
  exact mul_le_mul H1 H2 p0.le (by positivity)
 have P:((2*L+N+2)*(2*L+N+3)-(L+N+1)^2)≤(3*L^2+10*L+8)*(N+1):=by
  have H:0≤(3*L^2+8*L+5)*N:=by positivity
  nlinarith only [H,sq_nonneg L,l0]
 have U:((2*L+N+2)*(2*L+N+3)-(L+N+1)^2)*(N+1)≤
   (3*L^2+10*L+8)*((2*L+N+2)*(2*L+N+3)):=by
  calc
   _≤(3*L^2+10*L+8)*(N+1)*(N+1):=mul_le_mul_of_nonneg_right P p0.le
   _=(3*L^2+10*L+8)*(N+1)^2:=by ring
   _≤_:=mul_le_mul_of_nonneg_left D C
 change 1-(L+N+1)^2/((2*L+N+2)*(2*L+N+3))≤(3*L^2+10*L+8)/(N+1)
 rw [show 1-(L+N+1)^2/((2*L+N+2)*(2*L+N+3))=
   ((2*L+N+2)*(2*L+N+3)-(L+N+1)^2)/((2*L+N+2)*(2*L+N+3)) by
   field_simp [d0.ne']]
 exact (div_le_div_iff₀ d0 p0).mpr U

lemma B_bound(l n:ℕ):B l n≤1/(n+1:ℝ):=by
 induction l with
 | zero=>exact le_of_eq (bzero n)
 | succ l ih=>
  rw [left_ratio l n]
  have H: B l n * ratio l n ≤ 1/(n+1:ℝ):=
   (mul_le_of_le_one_right (Bpos l n).le (ratio_le_one l n)).trans ih
  simpa [ratio,mul_div_assoc] using H

lemma rem_nonneg(l n:ℕ):0≤remCoeff l n:=sub_nonneg.mpr (B_bound l n)

lemma errBound_step(l:ℕ):errBound l+ratioBound l≤errBound (l+1):=by
 unfold errBound ratioBound
 push_cast
 nlinarith [sq_nonneg (l:ℝ),show 0≤(l:ℝ) by positivity]

theorem rem_bound(l n:ℕ):remCoeff l n≤errBound l/(n+1:ℝ)^2:=by
 induction l with
 | zero=>
  unfold remCoeff
  rw [bzero,sub_self]
  unfold errBound;positivity
 | succ l ih=>
  have p:0<(n+1:ℝ):=by positivity
  have H:remCoeff (l+1) n=remCoeff l n+B l n*(1-ratio l n):=by
   unfold remCoeff
   rw [left_ratio]
   unfold ratio;ring
  rw [H]
  have P:=mul_le_mul (B_bound l n) (ratio_rem_bound l n)
    (sub_nonneg.mpr (ratio_le_one l n)) (by positivity :0≤1/(n+1:ℝ))
  calc
   _≤errBound l/(n+1:ℝ)^2+1/(n+1:ℝ)*(ratioBound l/(n+1:ℝ)):=add_le_add ih P
   _=(errBound l+ratioBound l)/(n+1:ℝ)^2:=by field_simp [p.ne'] <;> ring
   _≤_:=div_le_div_of_nonneg_right (errBound_step l) (by positivity)

theorem rem_summable(l:ℕ):Summable (remCoeff l):=by
 have S:Summable (fun n:ℕ=>1/(n+1:ℝ)^2):=by
  have H:Summable (fun n:ℕ=>((n:ℝ)^2)⁻¹):=
   Real.summable_nat_pow_inv.mpr (by decide)
  simpa [one_div,Nat.cast_add] using (summable_nat_add_iff 1).mpr H
 have M:=S.mul_left (errBound l)
 apply Summable.of_nonneg_of_le (rem_nonneg l) _ M
 intro n
 simpa [div_eq_mul_inv,one_mul] using rem_bound l n

#print axioms B_bound
#print axioms rem_bound
#print axioms rem_summable
end AdS5CFT4.SUSY.ZeroBalanced
