import AdS5CFT4.SUSY.OneLoopClosedDiscontinuity

/-! # The complete first row of simultaneous one-loop Mellin poles
Expand the actually resummed log²U answer at the other lightcone, V=0.
The coefficient of each V^n log²V is explicit, not just the double
lightcone corner. The source-side comparison is the m=0 slice of
Alday–Zhou (1912.02663), equations (3.14)–(3.15); their expansion
parameter is a=1/(4c), hence the conversion factor 16 at one loop. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.SUSY.OneLoopLC

def bin5 (n:ℕ):ℝ:=(n+5).choose 5
def crossed (n:ℕ):ℝ:=6*(shifted bin5 2 n+4*shifted bin5 1 n+bin5 n)
def topLog (V:ℝ):=6*(V^2+4*V+1)/(1-V)^6
def edge (n:ℕ):ℝ:=8*(3*(n:ℝ)^2+12*n+10)/(5*(n+1:ℝ)*(n+2)*(n+3))
def azNumer (t:ℝ):=32/5*(-40*t-8*t^2+36*t^3+12*t^4)
def azDenom (t:ℝ):=(t-1)*t*(t+1)*(t+2)*(t+3)
def readout (n:ℕ)(C:ℝ):=C*((n+1:ℝ)*(n+2)*(n+3))^2/16

theorem split_obs {V:ℝ}(v:0<V)(h:V<1):cut V=topLog V*(log V)^2+18*(1-V^2)*log V/(1-V)^6:=by
  rw [summed v h];unfold obs topLog;ring

theorem all_crossed {V:ℝ}(v:0<V)(h:V<1):HasSum (seq crossed V) (topLog V):=by
  have H:HasSum (seq bin5 V) (1/(1-V)^6):=by
    apply (hasSum_choose_mul_geometric_of_norm_lt_one 5 (by rwa [Real.norm_eq_abs,abs_of_pos v])).congr_fun
    intro n;unfold bin5 seq;ring
  have Q:=(((translate H 2).add ((translate H 1).mul_left 4)).add H).mul_left 6
  convert Q using 1
  · funext n;unfold seq crossed;ring
  · unfold topLog;ring

theorem choose5 (n:ℕ):bin5 n=(n+1:ℝ)*(n+2)*(n+3)*(n+4)*(n+5)/120:=by
  have A:bin5 n*120*TwistFour.fac n=TwistFour.fac (n+5):=by unfold bin5 TwistFour.fac;rw [mul_right_comm];exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n 5
  rw [show n+5=n+4+1 by omega,TwistFour.fs (n+4),show n+4=n+3+1 by omega,TwistFour.fs (n+3),
    show n+3=n+2+1 by omega,TwistFour.fs (n+2),show n+2=n+1+1 by omega,TwistFour.fs (n+1),TwistFour.fs n] at A
  push_cast at A;apply (mul_right_cancel₀ (TwistFour.fp n).ne')
  linear_combination A/120

theorem edge_match (n:ℕ):readout n (edge n)=crossed n:=by
  by_cases h:2≤n
  · unfold crossed shifted;rw [if_pos h,if_pos (by omega:1≤n),choose5,choose5,choose5]
    rw [Nat.cast_sub h,Nat.cast_sub (by omega:1≤n)];unfold readout edge;push_cast;field_simp;ring
  · have b:n<2:=by omega
    interval_cases n <;>norm_num [crossed,shifted,bin5,readout,edge,Nat.choose]

theorem edge_unique (n:ℕ)(C:ℝ):readout n C=crossed n ↔ C=edge n:=by
  rw [←edge_match];unfold readout;constructor
  · intro h;apply (mul_right_cancel₀ (show ((n+1:ℝ)*(n+2)*(n+3))^2≠0 by positivity));linarith only [h]
  · rintro rfl;rfl

/-- Polynomial form is well-defined even at the two removable integer
corners. At those corners `edge_unique` fixes the values from the
crossed position integral, not from a 0/0 division. -/
theorem az_polynomial (n:ℕ):16*edge n*azDenom n=azNumer n:=by
  unfold edge azDenom azNumer;field_simp;ring
theorem az_match {n:ℕ}(h:2≤n):16*edge n=azNumer n/azDenom n:=by
  apply (eq_div_iff ?_).mpr (az_polynomial n)
  unfold azDenom;have p:1<(n:ℝ):=by exact_mod_cast (by omega:1<n)
  positivity

#print axioms all_crossed
#print axioms edge_unique
end AdS5CFT4.SUSY.OneLoopLC
