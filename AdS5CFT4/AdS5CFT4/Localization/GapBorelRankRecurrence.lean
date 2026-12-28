import AdS5CFT4.Localization.GapBorelIntertwine
/-! # Genuine radial differential recurrence of the generated finite-rank Borel kernel
Use actual positively local derivatives and finite support. The independent
Hermite gap rank recurrence is transported by the verified linear Euler
intertwining. No Jacobi formula has entered this proof.
-/
noncomputable section
open Real Polynomial Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.GapRank
open GapBorel

theorem D_second_diff(h:ℕ){t:ℝ}(T:0<t):DifferentiableAt ℝ (deriv (D h)) t:=by
  let v:ℝ:=h+1/2
  have P:deriv (D h)=ᶠ[𝓝 t](fun x↦(D (h+1) x-v*D h x)/x):=by
    filter_upwards [lt_mem_nhds T] with x X
    exact (D_E h X).deriv
  have H:=(((D_E (h+1) T).sub ((D_E h T).const_mul v)).fun_div
    (hasDerivAt_id' t) T.ne')
  exact H.differentiableAt.congr_of_eventuallyEq P

theorem weight_even_fn(k:ℕ)(H:k%2=0):
    weight k=(fun x↦3/2*4^(k/2)*D (k/2) x):=by funext x;simp [weight,H]
theorem weight_odd_fn(k:ℕ)(H:k%2≠0):weight k=(fun _↦0):=by funext x;simp [weight,H]

theorem weight_diff(k:ℕ){t:ℝ}(T:0<t):DifferentiableAt ℝ (weight k) t:=by
  by_cases H:k%2=0
  · rw [weight_even_fn k H]
    exact (D_E (k/2) T).differentiableAt.const_mul _
  · rw [weight_odd_fn k H]
    exact differentiableAt_const _

theorem weight_second_diff(k:ℕ){t:ℝ}(T:0<t):DifferentiableAt ℝ (deriv (weight k)) t:=by
  by_cases H:k%2=0
  · rw [weight_even_fn k H,deriv_const_mul_field']
    exact (D_second_diff (k/2) T).const_mul _
  · rw [weight_odd_fn k H]
    simp

theorem weightL_exact(k:ℕ){t:ℝ}(T:0<t):
    t^2*deriv (deriv (weight k)) t+2*t*deriv (weight k) t=weightL k t:=by
  by_cases H:k%2=0
  · rw [weight_even_fn k H,deriv_const_mul_field',deriv_const_mul_field']
    simp only [weightL,H,if_true]
    linear_combination (3/2*4^(k/2))*Lh_exact (k/2) T
  · rw [weight_odd_fn k H]
    simp [weightL,H]

theorem liftL_exact(p:ℝ[X]){t:ℝ}(T:0<t):
    t^2*deriv (deriv (liftWeight p)) t+2*t*deriv (liftWeight p) t=liftL p t:=by
  have E:∀x:ℝ,0<x→deriv (liftWeight p) x=∑k∈p.support,p.coeff k*deriv (weight k) x:=by
    intro x X
    change deriv (fun y:ℝ↦∑k∈p.support,p.coeff k*weight k y) x=∑k∈p.support,p.coeff k*deriv (weight k) x
    rw [deriv_fun_sum (fun k _↦(weight_diff k X).const_mul (p.coeff k))]
    simp_rw [deriv_const_mul_field]
  have P:deriv (liftWeight p)=ᶠ[𝓝 t](fun x↦∑k∈p.support,p.coeff k*deriv (weight k) x):=by
    filter_upwards [lt_mem_nhds T] with x X
    exact E x X
  rw [P.deriv_eq,E t T,deriv_fun_sum (fun k _↦(weight_second_diff k T).const_mul (p.coeff k))]
  simp_rw [deriv_const_mul_field,mul_sum,←sum_add_distrib]
  simp only [liftL,Polynomial.sum_def]
  apply sum_congr rfl
  intro k _
  have H:=weightL_exact k T
  linear_combination (norm:=ring_nf) p.coeff k*H

theorem generated_rank(n:ℕ){t:ℝ}(T:0<t):
    t^2*deriv (deriv (generatedB (n+1))) t+2*t*deriv (generatedB (n+1)) t=
      R (n+1) (generatedB (n+2) t) (generatedB (n+1) t) (generatedB n t):=by
  have E(k:ℕ):generatedB k=liftWeight (JointHermite.gapPolynomial (k+2)):=
    (funext (lift_generated k)).symm
  rw [E (n+1),liftL_exact _ T,←lift_intertwine,←rank_measured n,rankPoly,
    lift_add,lift_sub,lift_C_mul,lift_C_mul,lift_C_mul]
  rw [show n+4=(n+2)+2 by omega,show n+3=(n+1)+2 by omega]
  simp_rw [lift_generated]
  unfold R
  push_cast
  ring

#print axioms liftL_exact
#print axioms generated_rank
end AdS5CFT4.Localization.GapRank
