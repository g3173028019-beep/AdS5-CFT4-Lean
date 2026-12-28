import AdS5CFT4.Localization.OneBoxWeakBeta
/-! Evaluate the actual beta recurrence in factorial form uniformly in
rank, with a directly computed real base value. -/
noncomputable section
namespace AdS5CFT4.Localization.OneBox

def betaClosed(n:ℕ):ℝ:=
  3*Real.pi*((2*n).factorial:ℝ)/(4*(4:ℝ)^n*(n.factorial:ℝ)*((n+2).factorial:ℝ))

theorem betaClosed_zero:betaClosed 0=3*Real.pi/8:=by norm_num [betaClosed,Nat.factorial]
theorem betaClosed_rec(n:ℕ):2*(n+3:ℝ)*betaClosed (n+1)=(2*n+1:ℝ)*betaClosed n:=by
  unfold betaClosed
  rw [show 2*(n+1)=2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ (2*n),
    Nat.factorial_succ n,show n+1+2=n+2+1 by omega,Nat.factorial_succ (n+2),pow_succ]
  push_cast
  have A:((n.factorial:ℕ):ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have B:(((n+2).factorial:ℕ):ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (n+2)
  field_simp [A,B]
  ring

theorem beta_actual_closed(n:ℕ):betaR n=betaClosed n:=by
  induction n with
  | zero=>rw [beta_zero,betaClosed_zero]
  | succ n ih=>
      have A:=beta_rec n
      have B:=betaClosed_rec n
      rw [ih] at A
      apply mul_left_cancel₀ (show 2*(n+3:ℝ)≠0 by positivity)
      exact A.trans B.symm

#print axioms beta_actual_closed
end AdS5CFT4.Localization.OneBox
