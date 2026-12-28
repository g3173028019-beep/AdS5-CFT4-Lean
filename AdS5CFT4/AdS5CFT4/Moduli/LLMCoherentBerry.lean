import AdS5CFT4.Moduli.LLMCoherentDeterminant
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Normalized Berry connection and curvature of the actual
determinant-state Gram. The radial coordinate is t=|z|². The charge
of the occupied hole *level* j is not the charge N−j carried by the
Schur polynomial multiplying it. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Hole
open Real MeasureTheory Finset
open scoped ComplexConjugate BigOperators
def basisWeight(j:ℕ)(t:ℝ):ℝ:=t^j/j.factorial
def moment(N m:ℕ)(t:ℝ):ℝ:=∑j∈range (N+1),(j:ℝ)^m*basisWeight j t
def slope(N m:ℕ)(t:ℝ):ℝ:=∑j∈range (N+1),(j:ℝ)^m*((j:ℝ)*t^(j-1)/j.factorial)
def angle(N:ℕ)(t:ℝ):ℝ:=moment N 1 t/moment N 0 t
def variance(N:ℕ)(t:ℝ):ℝ:=(∑j∈range (N+1),((j:ℝ)-angle N t)^2*basisWeight j t)/moment N 0 t

theorem norm_gram(N:ℕ)(z:ℂ):AdS5CFT4.Protected.Gaussian.inner (insertion N z) (insertion N z)=
    ((N.factorial:ℝ)*moment N 0 (‖z‖^2):ℝ):=by
  rw [overlap];simp [projector,diagonal_moment,moment,basisWeight]
theorem moment_slope(N m:ℕ)(t:ℝ):HasDerivAt (moment N m) (slope N m t) t:=by
  unfold moment slope;apply HasDerivAt.fun_sum;intro i _
  exact ((hasDerivAt_pow i t).div_const ((i.factorial:ℝ))).const_mul _
theorem euler_slope(N m:ℕ)(t:ℝ):t*slope N m t=moment N (m+1) t:=by
  unfold slope moment basisWeight;rw [mul_sum];apply sum_congr rfl;intro j _
  cases j with
  | zero=>simp
  | succ j=>simp only [Nat.succ_sub_one,pow_succ];ring
theorem total_pos(N:ℕ){t:ℝ}(h:0≤t):0<moment N 0 t:=by
  unfold moment
  apply sum_pos'
  · intro i _;unfold basisWeight;positivity
  · exact ⟨0,by simp,by simp [basisWeight]⟩
theorem angle_slope(N:ℕ){t:ℝ}(h:0≤t):HasDerivAt (angle N)
    ((slope N 1 t*moment N 0 t-moment N 1 t*slope N 0 t)/(moment N 0 t)^2) t:=
  (moment_slope N 1 t).div (moment_slope N 0 t) (total_pos N h).ne'
theorem centered(N:ℕ)(t a:ℝ):
    ∑j∈range (N+1),((j:ℝ)-a)^2*basisWeight j t=
      moment N 2 t-2*a*moment N 1 t+a^2*moment N 0 t:=by
  unfold moment;simp only [pow_one,pow_zero,one_mul,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro j _;ring

theorem curvature_variance(N:ℕ){t:ℝ}(h:0≤t):
    t*deriv (angle N) t=variance N t:=by
  rw [(angle_slope N h).deriv,variance,centered,angle]
  have hn:moment N 0 t≠0:=(total_pos N h).ne'
  have a:=euler_slope N 1 t;have b:=euler_slope N 0 t
  norm_num at a b;field_simp;linear_combination (moment N 0 t)*a-(moment N 1 t)*b
theorem curvature_nonnegative(N:ℕ){t:ℝ}(ht:0<t):0≤deriv (angle N) t:=by
  have v:0≤variance N t:=by
    unfold variance;apply div_nonneg _ (total_pos N ht.le).le
    exact sum_nonneg (fun i _↦mul_nonneg (sq_nonneg _) (by unfold basisWeight;positivity))
  rw [←curvature_variance N ht.le] at v;exact nonneg_of_mul_nonneg_right v ht

theorem origin(N:ℕ):angle N 0=0:=by
  unfold angle moment basisWeight;rw [sum_eq_zero (fun n _↦by cases n <;>simp),zero_div]
#print axioms norm_gram
#print axioms curvature_variance
end AdS5CFT4.Moduli.LLM.Hole
