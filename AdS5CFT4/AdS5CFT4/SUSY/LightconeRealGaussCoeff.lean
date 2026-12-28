import AdS5CFT4.SUSY.MarginalSpinGauss
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Arbitrary positive real zero-balanced half-weight h of the actual
identical-external DO Gauss seed. Its literal coefficients satisfy a_n≤M/(n+1)
by a summable multiplicative ratio bound, not integer-h extrapolation.
This supplies the individual ordinary block lightcone estimate needed
when removing finite primaries in the positive twist-accumulation proof. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter

def harmonicWeighted(h:ℝ)(n:ℕ):ℝ:=((n:ℝ)+1)*coeff h 0 n

def weightedRatio(h:ℝ)(n:ℕ):ℝ:=((n:ℝ)+2)*(h+n)^2/(((n:ℝ)+1)^2*(2*h+n))

def harmonicConstant(h:ℝ):ℝ:=3*h^2+1

lemma weighted_nonneg{h:ℝ}(H:0<h)(n:ℕ):0≤harmonicWeighted h n:=
  mul_nonneg (by positivity) (coeff_nonneg H 0 n)

lemma actual_weighted_step{h:ℝ}(H:0<h)(n:ℕ):
    harmonicWeighted h (n+1)=weightedRatio h n*harmonicWeighted h n:=by
  rw [harmonicWeighted,coeff_step H]
  unfold weightedRatio harmonicWeighted
  push_cast
  field_simp [show (n:ℝ)+1≠0 by positivity,show 2*h+(n:ℝ)≠0 by positivity]
  ring

lemma actual_weighted_ratio_diff{h:ℝ}(H:0<h)(n:ℕ):
    weightedRatio h n-1=((h^2-1)*(n:ℝ)+2*h*(h-1))/(((n:ℝ)+1)^2*(2*h+n)):=by
  unfold weightedRatio
  field_simp [show (n:ℝ)+1≠0 by positivity,show 2*h+(n:ℝ)≠0 by positivity]
  ring

lemma actual_ratio_exponential{h:ℝ}(H:0<h)(n:ℕ)(N:0<n):
    weightedRatio h n≤Real.exp (harmonicConstant h/((n:ℝ)*(n+1))):=by
  let x:ℝ:=n
  have X:0<x:=by dsimp [x];exact_mod_cast N
  have P:0<(x+1)^2*(2*h+x):=by positivity
  have B:(h^2-1)*x+2*h*(h-1)≤harmonicConstant h*(x+1):=by
    unfold harmonicConstant
    nlinarith [mul_nonneg (sq_nonneg h) X.le]
  have D:x*(x+1)^2≤(x+1)^2*(2*h+x):=by
    rw [mul_comm x]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have A:weightedRatio h n-1≤harmonicConstant h/(x*(x+1)):=by
    rw [actual_weighted_ratio_diff H]
    change ((h^2-1)*x+2*h*(h-1))/((x+1)^2*(2*h+x))≤_
    calc
      _≤harmonicConstant h*(x+1)/((x+1)^2*(2*h+x)):=div_le_div_of_nonneg_right B P.le
      _≤harmonicConstant h*(x+1)/(x*(x+1)^2):=div_le_div_of_nonneg_left (by unfold harmonicConstant;positivity) (by positivity) D
      _=_:=by field_simp [X.ne',show x+1≠0 by positivity]
  have E:=Real.add_one_le_exp (harmonicConstant h/(x*(x+1)))
  change weightedRatio h n≤Real.exp (harmonicConstant h/(x*(x+1)))
  linarith

theorem actual_weighted_bound{h:ℝ}(H:0<h)(n:ℕ):
    harmonicWeighted h (n+1)≤harmonicWeighted h 1*Real.exp (harmonicConstant h*(1-1/((n:ℝ)+1))):=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [actual_weighted_step H]
    have X:0<(n:ℝ)+1:=by positivity
    have P:=actual_ratio_exponential H (n+1) (Nat.succ_pos _)
    calc
      _≤Real.exp (harmonicConstant h/(((n+1:ℕ):ℝ)*((n+1:ℕ)+1)))*harmonicWeighted h (n+1):=
        mul_le_mul_of_nonneg_right P (weighted_nonneg H _)
      _≤Real.exp (harmonicConstant h/(((n+1:ℕ):ℝ)*((n+1:ℕ)+1)))*
          (harmonicWeighted h 1*Real.exp (harmonicConstant h*(1-1/((n:ℝ)+1)))):=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _=_:=by
        push_cast
        rw [←mul_assoc,mul_comm (Real.exp _) (harmonicWeighted h 1),mul_assoc,←Real.exp_add]
        congr 2
        field_simp [X.ne',show (n:ℝ)+1+1≠0 by positivity]
        ring

def realGaussBound(h:ℝ):ℝ:=1+harmonicWeighted h 1*Real.exp (harmonicConstant h)

lemma realGaussBound_pos{h:ℝ}(H:0<h):0<realGaussBound h:=by
  unfold realGaussBound
  linarith [mul_nonneg (weighted_nonneg H 1) (Real.exp_pos (harmonicConstant h)).le]

theorem actual_real_gauss_coeff_bound{h:ℝ}(H:0<h)(n:ℕ):coeff h 0 n≤realGaussBound h/((n:ℝ)+1):=by
  apply (le_div_iff₀ (by positivity :0<(n:ℝ)+1)).mpr
  rw [mul_comm]
  change harmonicWeighted h n≤realGaussBound h
  cases n with
  | zero=>
    simp [harmonicWeighted,coeff_zero,realGaussBound,weighted_nonneg H 1,mul_nonneg]
    exact mul_nonneg (weighted_nonneg H 1) (Real.exp_pos _).le
  | succ n=>
    apply (actual_weighted_bound H n).trans
    have P:Real.exp (harmonicConstant h*(1-1/((n:ℝ)+1)))≤Real.exp (harmonicConstant h):=
      Real.exp_le_exp.mpr (by
        have A:0≤harmonicConstant h:=by unfold harmonicConstant;positivity
        have B:0≤1/((n:ℝ)+1):=by positivity
        nlinarith [mul_nonneg A B])
    unfold realGaussBound
    linarith [mul_le_mul_of_nonneg_left P (weighted_nonneg H 1)]

#print axioms actual_weighted_ratio_diff
#print axioms actual_weighted_bound
#print axioms actual_real_gauss_coeff_bound
end AdS5CFT4.SUSY.MarginalSpin
