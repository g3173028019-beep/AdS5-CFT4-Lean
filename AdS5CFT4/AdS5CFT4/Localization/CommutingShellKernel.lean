import AdS5CFT4.Localization.CommutingShellEnergy
/-! # Measured log kernel between two uniform radial shells
In logarithmic radius x,y the independently integrated spherical
angle gives K=max(x,y)+exp(-2|x-y|)/3−exp(-4|x-y|)/24.
The conditional negative-definiteness argument below uses this
measured kernel, not a general guessed log interaction.
-/
open Real
noncomputable section
namespace AdS5CFT4.Localization.CommutingShellKernel
open CommutingShellLogJet CommutingShellVariational CommutingShellEnergy

def amp(x y:ℝ):ℝ:=exp (-2*|x-y|)
def K(x y:ℝ):ℝ:=max x y+amp x y/3-(amp x y)^2/24
theorem symmetric(x y:ℝ):K x y=K y x:=by
  unfold K amp;rw [max_comm,abs_sub_comm]
theorem diag(x:ℝ):K x x=x+7/24:=by simp [K,amp] <;>ring
theorem avg_le_one{q:ℝ}(Q0:0≤q)(Q1:q≤1):avg q=q^2/3-q^4/24:=by
  rcases Q1.eq_or_lt with E|E
  · rw [E,at_shell];norm_num
  · exact actual_inside Q0 E
theorem measured_kernel(x y:ℝ):K x y=log (exp y)+avg (exp x/exp y):=by
  have E:exp x/exp y=exp (x-y):=by rw [exp_sub]
  rw [log_exp,E]
  by_cases H:x≤y
  · have Q:exp (x-y)≤1:=exp_le_one_iff.mpr (sub_nonpos.mpr H)
    rw [avg_le_one (exp_pos _).le Q]
    have A:amp x y=(exp (x-y))^2:=by
      unfold amp;rw [abs_of_nonpos (sub_nonpos.mpr H),←exp_natCast_mul]
      congr 1 <;>ring
    unfold K
    rw [max_eq_right H,A];ring

  · have H':y<x:=lt_of_not_ge H
    have Q:1<exp (x-y):=one_lt_exp_iff.mpr (sub_pos.mpr H')
    rw [reciprocal Q,log_exp,show 1/exp (x-y)=exp (y-x) by rw [one_div,←exp_neg];congr 1;ring,
      avg_le_one (exp_pos _).le (exp_le_one_iff.mpr (sub_nonpos.mpr H'.le))]
    have A:amp x y=(exp (y-x))^2:=by
      unfold amp;rw [abs_of_nonneg (sub_nonneg.mpr H'.le),←exp_natCast_mul]
      congr 1 <;>ring
    unfold K
    rw [max_eq_left H'.le,A];ring


#print axioms measured_kernel
end AdS5CFT4.Localization.CommutingShellKernel
