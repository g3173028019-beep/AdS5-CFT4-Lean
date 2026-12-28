import AdS5CFT4.Localization.OneBoxWeakCoefficient
import AdS5CFT4.Localization.OneBoxBetaFactorial
import AdS5CFT4.Localization.OneBoxJacobiOne
/-! # First all-rank charged response coefficient
Independently computed one-box weak Gaussian scaling derivative and
the independently computed finite Jacobi kernel coincide. The factor
one eighth is fixed by s=1/(2√Y), hence H''(0)/8 in the 1/Y source jet,
where Y=4π²/g². The full finite-Y Laplacian matching and general
multi-box residues are not inferred from this coefficient identity. -/
noncomputable section
namespace AdS5CFT4.Localization.OneBox

theorem choose_fact(n:ℕ):
    (((2*(n+2)-1).choose (n+2):ℕ):ℝ)*(((n+2).factorial:ℕ):ℝ)*
      (((n+1).factorial:ℕ):ℝ)=(((2*n+3).factorial:ℕ):ℝ):=by
  have H:=Nat.choose_mul_factorial_mul_factorial (n:=2*(n+2)-1) (k:=n+2) (by omega)
  rw [show 2*(n+2)-1-(n+2)=n+1 by omega,show 2*(n+2)-1=2*n+3 by omega] at H
  exact_mod_cast H

theorem oneBox_first_coeff(n:ℕ):
    deriv (deriv (weakMass (n+2))) 0/8=DGWRankPolynomial.B (n+2) 1:=by
  rw [weakMass_second (by omega),show n+2-2=n by omega,A_integral_beta,beta_actual_closed,
    original_B_one (by omega)]
  unfold betaClosed
  rw [show 2*(n+1)=2*n+2 by omega,show n+1+2=n+3 by omega,Nat.factorial_succ (n+2)]
  have C:=choose_fact n
  rw [show 2*n+3=2*n+2+1 by omega,Nat.factorial_succ (2*n+2)] at C
  push_cast at C
  push_cast
  rw [show 2*(n+2)+1=2*(n+1)+3 by omega,pow_add (2:ℝ),pow_mul]
  norm_num
  have A:(((n+1).factorial:ℕ):ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (n+1)
  have B:(((n+2).factorial:ℕ):ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (n+2)
  have K:2*(n:ℝ)+3≠0:=by positivity
  have L:(n:ℝ)+3≠0:=by positivity
  have F:(((2*n+2).factorial:ℕ):ℝ)=
      (((2*(n+2)-1).choose (n+2):ℕ):ℝ)*(((n+2).factorial:ℕ):ℝ)*
      (((n+1).factorial:ℕ):ℝ)/(2*(n:ℝ)+3):=by
    apply (eq_div_iff K).mpr
    linear_combination (norm:=ring) -C
  rw [F,show 2*((n:ℝ)+2)-1=2*(n:ℝ)+3 by ring,
      show (n:ℝ)+2+1=(n:ℝ)+3 by ring]
  field_simp [A,B,K,L,Real.pi_ne_zero,pow_ne_zero _ (by norm_num:(4:ℝ)≠0)]
  ring

#print axioms oneBox_first_coeff
end AdS5CFT4.Localization.OneBox
