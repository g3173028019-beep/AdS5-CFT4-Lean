import AdS5CFT4.Localization.DGWRankLattice
import AdS5CFT4.Localization.DGWRankJet
/-! # Global polynomial remainder control for the weak Borel coefficients
Factor the actual kernel numerator once and twice after its exact
linear coefficient. This is not a local Taylor estimate extended
past its radius of convergence: the exact rational residual has
a polynomial numerator of bounded degree, giving global uniform
bounds and continuous values at the origin. These are the needed
dominators for a genuine Gaussian Borel sum over Matsubara modes.
-/
open Polynomial Finset Real
noncomputable section
namespace AdS5CFT4.Localization.DGWRankBorelBounds
open DGWRankPolynomial DGWRankLattice DGWRankJet
def b1(n:ℕ):ℝ:=(3/2)*(n:ℝ)*((n:ℝ)^2-1)
def b2(n:ℕ):ℝ:= -(25/4)*(n:ℝ)^2*((n:ℝ)^2-1)
theorem radial_zero {n:ℕ}(H:2≤n):(radialPoly n).eval 0=b1 n:=by
  have E:=congrArg (fun p:ℝ[X] ↦p.derivative.eval 0) (radial_factor H)
  simp [derivative_mul,Q_d1 H,b1] at E
  exact E
theorem radial_d1 {n:ℕ}(H:2≤n):
    (radialPoly n).derivative.eval 0=(3/2-13/4*(n:ℝ))*(n:ℝ)*((n:ℝ)^2-1):=by
  have E:=congrArg (fun p:ℝ[X] ↦p.derivative.derivative.eval 0) (radial_factor H)
  simp [derivative_mul,Q_d2 H] at E
  linear_combination E/2
def remPoly(n:ℕ):ℝ[X]:=radialPoly n-C (b1 n)*(1+X)^(2*n+1)
def secondPoly(n:ℕ):ℝ[X]:=remPoly n /ₘ X
theorem R_zero {n:ℕ}(H:2≤n):(remPoly n).eval 0=0:=by simp [remPoly,radial_zero H]
theorem second_factor {n:ℕ}(H:2≤n):X*secondPoly n=remPoly n:=by
  have E:=modByMonic_add_div (remPoly n) (X-C (0:ℝ))
  rw [modByMonic_X_sub_C_eq_C_eval,R_zero H,C_0,zero_add,sub_zero] at E
  exact E
theorem R_degree {n:ℕ}(H:2≤n):(remPoly n).natDegree≤2*n+1:=by
  unfold remPoly
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · have E:=radial_degree H;omega
  · apply (natDegree_C_mul_le _ _).trans
    simpa using (natDegree_pow_le_of_le (p:=(1+X:ℝ[X])) (m:=1) (2*n+1) (by compute_degree))
theorem second_degree {n:ℕ}(H:2≤n):(secondPoly n).natDegree≤2*n:=by
  unfold secondPoly
  rw [natDegree_divByMonic _ monic_X,natDegree_X]
  have E:=R_degree H;omega
theorem second_zero {n:ℕ}(H:2≤n):(secondPoly n).eval 0=b2 n:=by
  have E:=congrArg (fun p:ℝ[X] ↦p.derivative.eval 0) (second_factor H)
  simp [remPoly,derivative_mul,derivative_pow,radial_d1 H,b1,b2,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at E
  rw [E];unfold b2;ring
def q1(n:ℕ)(t:ℝ):ℝ:=(radialPoly n).eval t/(1+t)^(2*n+1)
def q2(n:ℕ)(t:ℝ):ℝ:=(secondPoly n).eval t/(1+t)^(2*n+1)
theorem q1_zero {n:ℕ}(H:2≤n):q1 n 0=b1 n:=by unfold q1;simp [radial_zero H]
theorem q2_zero {n:ℕ}(H:2≤n):q2 n 0=b2 n:=by unfold q2;simp [second_zero H]
theorem q1_cont(n:ℕ):ContinuousAt (q1 n) 0:=by unfold q1;fun_prop (disch:=norm_num)
theorem q2_cont(n:ℕ):ContinuousAt (q2 n) 0:=by unfold q2;fun_prop (disch:=norm_num)
theorem exact_first {n:ℕ}(H:2≤n)(t:ℝ):B n t=t*q1 n t:=by
  unfold B q1;rw [←radial_factor H,eval_mul,eval_X];ring
theorem exact_second {n:ℕ}(H:2≤n){t:ℝ}(T:0≤t):
    B n t=b1 n*t+t^2*q2 n t:=by
  unfold B q2
  have E:=congrArg (eval t) (second_factor H)
  simp only [eval_mul,eval_X,remPoly,eval_sub,eval_C,eval_pow,eval_add,eval_one] at E
  rw [←radial_factor H,eval_mul,eval_X]
  rw [show (radialPoly n).eval t=t*(secondPoly n).eval t+b1 n*(1+t)^(2*n+1) by linarith only [E]]
  field_simp [show 1+t≠0 by positivity] <;>ring
def M2(n:ℕ):ℝ:=∑i∈range (2*n+1), |(secondPoly n).coeff i|
theorem M2_nonneg(n:ℕ):0≤M2 n:=by unfold M2;exact sum_nonneg fun _ _ ↦abs_nonneg _
theorem q1_bound {n:ℕ}(H:2≤n){t:ℝ}(T:0≤t):|q1 n t|≤coefficientMass n:=by
  unfold q1
  rw [abs_div,abs_of_pos (show 0 < (1+t)^(2*n+1) by positivity)]
  have A:=poly_bound (radialPoly n) (radial_degree H) T
  rw [show 2*n-2+1=2*n-1 by omega] at A
  change |(radialPoly n).eval t|≤coefficientMass n*(1+t)^(2*n-2) at A
  apply (div_le_div_of_nonneg_right A (by positivity)).trans
  apply (div_le_iff₀ (by positivity)).2
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1≤1+t) (by omega)) (mass_nonneg n)
theorem q2_bound {n:ℕ}(H:2≤n){t:ℝ}(T:0≤t):|q2 n t|≤M2 n:=by
  unfold q2
  rw [abs_div,abs_of_pos (show 0 < (1+t)^(2*n+1) by positivity)]
  have A:=poly_bound (secondPoly n) (second_degree H) T
  change |(secondPoly n).eval t|≤M2 n*(1+t)^(2*n) at A
  apply (div_le_div_of_nonneg_right A (by positivity)).trans
  apply (div_le_iff₀ (by positivity)).2
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1≤1+t) (by omega)) (M2_nonneg n)
#print axioms exact_second
#print axioms second_zero
#print axioms q2_bound
end AdS5CFT4.Localization.DGWRankBorelBounds
