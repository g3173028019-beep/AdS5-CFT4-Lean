import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic
/-! # The finite-rank Cartan Cardy action from the actual convergent Fourier series
The two open strips with Σx=1,2 have opposite cubic signs. Its periodic
continuation has other chambers and cannot be replaced globally by one
polynomial. This file evaluates the clumped *plethystic exponent*,
not the Haar density at a coinciding torus point (where it vanishes). -/
open Real Set
noncomputable section
namespace AdS5CFT4.SUSY.IndexBernoulli
def B(x:ℝ):=x^3-3*x^2/2+x/2
theorem sine(x:ℝ)(h:x∈Icc (0:ℝ) 1):
    HasSum (fun n:ℕ↦sin (2*π*n*x)/(n:ℝ)^3) (2*π^3/3*B x):=by
  have H:=hasSum_one_div_nat_pow_mul_sin (k:=1) one_ne_zero h
  have P:((Polynomial.bernoulli 3).map (algebraMap ℚ ℝ)).eval x=B x:=by
    simp [Polynomial.bernoulli_def,Finset.sum_range_succ,Polynomial.eval_monomial,
      bernoulli_zero,bernoulli_one,bernoulli_two,bernoulli_three,Nat.choose,B];ring
  convert! H using 1
  · ext n;norm_num;ring
  · norm_num at P ⊢;rw [P];ring
def wave(n:ℕ)(x:ℝ):ℂ:=Complex.exp ((2*π*n*x:ℝ)*Complex.I)
theorem add (n:ℕ)(x y:ℝ):wave n (x+y)=wave n x*wave n y:=by
  unfold wave;rw [←Complex.exp_add];congr 1;push_cast;ring
theorem period(n m:ℕ):wave n (m:ℝ)=1:=by
  unfold wave;convert Complex.exp_nat_mul_two_pi_mul_I (n*m) using 2;push_cast;ring
theorem neg(n:ℕ)(x:ℝ):wave n (-x)=(wave n x)⁻¹:=by unfold wave;rw [←Complex.exp_neg];congr 1;push_cast;ring
theorem sinDiff(n:ℕ)(x:ℝ):wave n x-(wave n x)⁻¹=2*Complex.I*(sin (2*π*n*x):ℝ):=by
  rw [←neg];unfold wave;rw [show 2*π*(n:ℝ)*(-x)= -(2*π*n*x) by ring]
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg];ring
def num(n:ℕ)(x y z:ℝ):ℂ:= -(1-wave n x)*(1-wave n y)*(1-wave n z)
theorem phases (n m:ℕ)(x y z:ℝ)(bal:x+y+z=m):
    num n x y z=2*Complex.I*((sin (2*π*n*x)+sin (2*π*n*y)+sin (2*π*n*z):ℝ):ℂ):=by
  have U:wave n x*wave n y*wave n z=1:=by rw [←add,←add,bal,period]
  have T(a:ℝ):wave n a≠0:=Complex.exp_ne_zero _
  rw [Complex.ofReal_add,Complex.ofReal_add,mul_add,mul_add,←sinDiff,←sinDiff,←sinDiff]
  have X:(wave n x)⁻¹=wave n y*wave n z:=by field_simp [T x];linear_combination (norm:=ring_nf) -U
  have Y:(wave n y)⁻¹=wave n x*wave n z:=by field_simp [T y];linear_combination (norm:=ring_nf) -U
  have Z:(wave n z)⁻¹=wave n x*wave n y:=by field_simp [T z];linear_combination (norm:=ring_nf) -U
  rw [X,Y,Z];unfold num;linear_combination (norm:=ring_nf) U
theorem chamber1 {x y z:ℝ}(h:x+y+z=1):B x+B y+B z=3*x*y*z:=by
  have Z:z=1-x-y:=by linarith
  rw [Z];unfold B;ring
theorem chamber2 {x y z:ℝ}(h:x+y+z=2):B x+B y+B z= -3*(1-x)*(1-y)*(1-z):=by
  have Z:z=2-x-y:=by linarith
  rw [Z];unfold B;ring
theorem coefficient {x y z:ℝ}(a:x∈Icc (0:ℝ) 1)(b:y∈Icc (0:ℝ) 1)(c:z∈Icc (0:ℝ) 1)(m:ℕ)(balance:x+y+z=m):
    HasSum (fun n:ℕ↦num n x y z/(n:ℂ)^3)
      (2*Complex.I*((2*π^3/3*(B x+B y+B z):ℝ):ℂ)):=by
  have H:=((sine x a).add (sine y b)).add (sine z c)
  have C:=(Complex.hasSum_ofReal.2 H).mul_left (2*Complex.I)
  convert! C using 1
  · ext n;rw [phases n m x y z balance];push_cast;ring
  · push_cast;ring
#print axioms phases
#print axioms coefficient
end AdS5CFT4.SUSY.IndexBernoulli
