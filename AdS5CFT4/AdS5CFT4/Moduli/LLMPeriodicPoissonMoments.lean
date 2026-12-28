import AdS5CFT4.Moduli.LLMQuantumEdge
/-! Poisson moments of the *actual quantum coherent projector*
weights and a finite uniform discrete derivative bound. This
allows all periodic occupancy spacings k using bounded variation
rather than special trig identities for k=2. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Periodic
open Real Filter Finset
open scoped Topology BigOperators

theorem weight_succ_identity(x:ℝ)(n:ℕ):
    ((n+1:ℕ):ℝ)*weight x (n+1)=x*weight x n:=by
  unfold weight
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  field_simp [Nat.factorial_ne_zero n] <;>ring

theorem poisson_first{x:ℝ}(xp:0≤x):
    HasSum (fun n:ℕ=>(n:ℝ)*weight x n) x:=by
  have T:HasSum (fun n:ℕ=>((n+1:ℕ):ℝ)*weight x (n+1)) x:=by
    simp_rw [weight_succ_identity]
    simpa using (weights_sum xp).mul_left x
  apply (hasSum_nat_add_iff' 1).1
  simpa using T

theorem factorial_second{x:ℝ}(xp:0≤x):
    HasSum (fun n:ℕ=>(n:ℝ)*((n:ℝ)-1)*weight x n) (x^2):=by
  have T:HasSum (fun n:ℕ=>((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)*weight x (n+2)) (x^2):=by
    have E(n:ℕ):((n+2:ℕ):ℝ)*(((n+2:ℕ):ℝ)-1)*weight x (n+2)=x^2*weight x n:=by
      have A:=weight_succ_identity x (n+1)
      have B:=weight_succ_identity x n
      push_cast at A B ⊢
      linear_combination (↑n+1)*A+x*B
    simp_rw [E]
    simpa using (weights_sum xp).mul_left (x^2)
  apply (hasSum_nat_add_iff' 2).1
  simpa [sum_range_succ] using T

theorem poisson_variance{x:ℝ}(xp:0≤x):
    HasSum (fun n:ℕ=>((n:ℝ)-x)^2*weight x n) x:=by
  have A:=factorial_second xp
  have B:=poisson_first xp
  have C:HasSum (fun n:ℕ=>((n:ℝ)-x)^2*weight x n) (x^2+x-2*x*x+x^2*1):=by
    convert (((A.add B).sub (B.mul_left (2*x))).add ((weights_sum xp).mul_left (x^2))) using 1
    funext n
    ring
  convert C using 1
  ring

def variation(x:ℝ)(M:ℕ):ℝ:=∑n∈range M,|weight x (n+1)-weight x n|

theorem weight_step_diff{x:ℝ}(xp:0<x)(n:ℕ):
    |weight x (n+1)-weight x n|=
      |((n+1:ℕ):ℝ)-x| *weight x (n+1)/x:=by
  have E:=weight_succ_identity x n
  have S:weight x (n+1)-weight x n=
      -(((n+1:ℕ):ℝ)-x)*weight x (n+1)/x:=by field_simp [xp.ne'];linear_combination E
  rw [S,abs_div,abs_mul,abs_neg,abs_of_pos xp,abs_of_nonneg (weights_nonneg xp.le _)]

theorem absolute_deviation_bound{x:ℝ}(xp:0≤x)(M:ℕ):
    (∑n∈range M,|(n:ℝ)-x| *weight x n)≤sqrt x:=by
  let f:=fun n:ℕ=>((n:ℝ)-x)^2*weight x n
  let g:=weight x
  have N(n:ℕ):0≤f n:=by unfold f;positivity [weights_nonneg xp n]
  have M0(n:ℕ):0≤g n:=weights_nonneg xp n
  have CS:=Real.sum_sqrt_mul_sqrt_le (range M) N M0
  have E(n:ℕ):sqrt (f n)*sqrt (g n)=|(n:ℝ)-x| *weight x n:=by
    unfold f g
    rw [sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,mul_assoc,←pow_two,sq_sqrt (weights_nonneg xp n)]
  simp_rw [E] at CS
  have V:(∑n∈range M,f n)≤x:=by
    rw [←(poisson_variance xp).tsum_eq]
    exact (poisson_variance xp).summable.sum_le_tsum _ (fun n _=>N n)
  have W:(∑n∈range M,g n)≤1:=(bounded_sea M xp).2
  calc
    _≤sqrt (∑n∈range M,f n)*sqrt (∑n∈range M,g n):=CS
    _≤sqrt x*sqrt 1:=mul_le_mul (sqrt_le_sqrt V) (sqrt_le_sqrt W) (sqrt_nonneg _) (sqrt_nonneg _)
    _=_:=by simp

theorem variation_bound{x:ℝ}(xp:0<x)(M:ℕ):variation x M≤sqrt x/x:=by
  unfold variation
  simp_rw [weight_step_diff xp,div_eq_mul_inv]
  rw [←sum_mul]
  have C:=absolute_deviation_bound xp.le (M+1)
  rw [sum_range_succ'] at C
  have D:(∑n∈range M,|((n+1:ℕ):ℝ)-x| *weight x (n+1))≤sqrt x:=by
    have P:0≤|(0:ℝ)-x| *weight x 0:=mul_nonneg (abs_nonneg _) (weights_nonneg xp.le _)
    push_cast at C ⊢
    linarith
  exact mul_le_mul_of_nonneg_right D (inv_nonneg.mpr xp.le)

#print axioms poisson_variance
#print axioms absolute_deviation_bound
#print axioms variation_bound
end AdS5CFT4.Moduli.LLM.Periodic
