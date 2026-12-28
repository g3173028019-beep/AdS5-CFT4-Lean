import AdS5CFT4.Gauge.FuchsTaylorInverse
import Mathlib.Analysis.SpecificLimits.Normed
/-! Convergent Frobenius coefficient recurrence for an actual
linear regular-singular system x y'=A(x)y. Bounded shift inverses
and the geometric growth of actual analytic coefficients give
an explicit positive convergence radius. No formal series
existence is confused with analytic convergence. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Complex Finset
open scoped BigOperators
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
def coeff(A:ℕ→End E)(a:E)(n:ℕ):E:=
  match n with
  |0=>a
  |n+1=>invShift (A 0) n (∑j:Fin (n+1),A (j.val+1) (coeff A a (n-j.val)))
termination_by n
decreasing_by omega
theorem coeff_zero(A:ℕ→End E)(a:E):coeff A a 0=a:=by rw [coeff]
theorem coeff_succ(A:ℕ→End E)(a:E)(n:ℕ):
    coeff A a (n+1)=invShift (A 0) n (∑j:Fin (n+1),A (j.val+1) (coeff A a (n-j.val))):=by rw [coeff]
theorem coeff_residual(A:ℕ→End E)(a:E)(n:ℕ)(U:IsUnit (shift (A 0) (n+1))):
    ((n+1:ℕ):ℂ) • coeff A a (n+1)= A 0 (coeff A a (n+1))+
      ∑j:Fin (n+1),A (j.val+1) (coeff A a (n-j.val)):=by
  have H:=inv_shift_read (A 0) n U (∑j:Fin (n+1),A (j.val+1) (coeff A a (n-j.val)))
  rw [←coeff_succ A a n] at H
  exact (eq_add_of_sub_eq H).trans (add_comm _ _)
theorem half_geom_bound(n:ℕ):∑j:Fin (n+1),(1/2:ℝ)^j.val≤2:=by
  rw [Fin.sum_univ_eq_sum_range]
  have S:Summable (fun j:ℕ=>(1/2:ℝ)^j):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have B:=S.sum_le_tsum (range (n+1)) (fun j _=>by positivity :∀j:ℕ,j∉range (n+1)→0≤(1/2:ℝ)^j)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at B
  norm_num at B
  exact B
theorem coeff_growth(A:ℕ→End E)(a:E)(M R K D S:ℝ)(mp:0<M)(rp:0<R)(kp:1≤K)(dp:0<D)
    (sp:1≤S)(rS:2*R≤S)(kS:2*K*M*R≤S)(a0:‖a‖≤D)
    (B:∀n,‖A n‖≤M*R^n)(I:∀n:ℕ,‖invShift (A 0) n‖≤K):
    ∀n:ℕ,‖coeff A a n‖≤D*S^n:=by
  have kn:0≤K:=by linarith
  have s0:0<S:=by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n IH=>
    cases n with
    | zero=>simpa [coeff_zero] using a0
    | succ n=>
      rw [coeff_succ]
      have T (j:Fin (n+1)):‖A (j.val+1) (coeff A a (n-j.val))‖≤M*R*D*S^n*(1/2:ℝ)^j.val:=by
        have J:j.val≤n:=by omega
        calc
          _ ≤ ‖A (j.val+1)‖*‖coeff A a (n-j.val)‖:=(A _).le_opNorm _
          _ ≤ M*R^(j.val+1)*(D*S^(n-j.val)):=mul_le_mul (B _) (IH _ (by omega)) (norm_nonneg _) (by positivity)
          _ = M*R*D*S^n*(R/S)^j.val:=by
            rw [pow_succ R,div_pow]
            field_simp [pow_ne_zero j.val s0.ne']
            rw [←pow_add, Nat.sub_add_cancel J] <;>ring
          _ ≤ _:=by
            have rq:R/S≤1/2:=(div_le_iff₀ s0).mpr (by linarith)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg rp.le s0.le) rq j.val) (by positivity)
      calc
        _ ≤ ‖invShift (A 0) n‖*‖∑j:Fin (n+1),A (j.val+1) (coeff A a (n-j.val))‖:=
          (invShift (A 0) n).le_opNorm _
        _ ≤ K*(∑j:Fin (n+1),‖A (j.val+1) (coeff A a (n-j.val))‖):=
          mul_le_mul (I n) (norm_sum_le _ _) (norm_nonneg _) kn
        _ ≤ K*(∑j:Fin (n+1),M*R*D*S^n*(1/2:ℝ)^j.val):=by
          gcongr;exact T _
        _ = K*(M*R*D*S^n*(∑j:Fin (n+1),(1/2:ℝ)^j.val)):=by simp only [Finset.mul_sum] <;>apply Finset.sum_congr rfl <;>intro j hj <;>ring
        _ ≤ 2*K*M*R*D*S^n:=by
          have E:=mul_le_mul_of_nonneg_left (half_geom_bound n) (show 0≤K*(M*R*D*S^n) by positivity)
          linarith only [E]
        _ ≤ D*S^(n+1):=by
          rw [pow_succ]
          have E:=mul_le_mul_of_nonneg_right kS (show 0≤D*S^n by positivity)
          nlinarith
theorem convergent_growth(A:ℕ→End E)(a:E)(U:∀n≥1,IsUnit (shift (A 0) n))
    (M R:ℝ)(mp:0<M)(rp:0<R)(B:∀n,‖A n‖≤M*R^n):
    ∃D S:ℝ,0<D∧1≤S∧∀n,‖coeff A a n‖≤D*S^n:=by
  obtain ⟨K,K1,I⟩:=inv_shift_uniform (A 0) U
  let D:=‖a‖+1
  let S:=1+2*R+2*K*M*R
  have S1:1≤S:=by dsimp [S];nlinarith [mul_nonneg (mul_nonneg (show 0≤K by linarith) mp.le) rp.le]
  refine ⟨D,S,by unfold D;positivity,S1,?_⟩
  apply coeff_growth A a M R K D S mp rp K1 (by unfold D;positivity) S1 _ _ _ B I
  · dsimp [S];nlinarith [mul_nonneg (mul_nonneg (show 0≤K by linarith) mp.le) rp.le]
  · dsimp [S];linarith
  · dsimp [D];linarith
#print axioms coeff_residual
#print axioms convergent_growth
end AdS5CFT4.Gauge.FuchsTaylor
