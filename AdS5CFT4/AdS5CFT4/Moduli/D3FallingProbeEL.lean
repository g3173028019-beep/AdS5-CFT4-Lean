import AdS5CFT4.Moduli.D3FallingProbeClock

/-! The explicit proper-time embedding is an actual selected
Euler–Lagrange trajectory, not just an energy shell condition.
Compute second radial jet and time-coordinate momentum in the
physical parameter orientation. -/
noncomputable section
namespace AdS5CFT4.Moduli.FallingProbe
open Real Filter Set
open scoped Topology

def radialSecond(L E τ:ℝ):ℝ:=4*E*L^2/(radius L E τ)^3-
    3*(E*L^3+4*E*L^2*τ)*radialPrime L E τ/(radius L E τ)^4

theorem radial_second_jet {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    HasDerivAt (radialPrime L E) (radialSecond L E τ) τ:=by
  have N:HasDerivAt (fun s=>E*L^3+4*E*L^2*s) (4*E*L^2) τ:=by
    simpa using ((hasDerivAt_id τ).const_mul (4*E*L^2)).const_add (E*L^3)
  apply (N.div ((physical_radial_jet lp ep tp).pow 3) (pow_ne_zero 3 (radius_pos lp ep tp).ne')).congr_deriv
  unfold radialSecond
  simp only [Pi.pow_apply]
  field_simp [(radius_pos lp ep tp).ne']
  ring

theorem timePrime_diff {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    DifferentiableAt ℝ (timePrime L E) τ:=by
  have R: DifferentiableAt ℝ (radius L E) τ:=(physical_radial_jet lp ep tp).differentiableAt
  have P:=radius_pos lp ep tp
  have H:DifferentiableAt ℝ (fun s=>h L (radius L E s)) τ:=by
    unfold h;exact (hasDerivAt_const τ (L^4)).differentiableAt.div (R.pow 4) (pow_ne_zero 4 P.ne')
  unfold timePrime
  exact ((hasDerivAt_const τ (-L)).differentiableAt.div R P.ne').mul ((H.mul_const E).const_add 1)

theorem velocity_diff {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    DifferentiableAt ℝ (velocity L E) τ:=by
  unfold velocity
  exact (radial_second_jet lp ep tp).differentiableAt.div (timePrime_diff lp ep tp)
    (timePrime_neg lp ep tp).ne

theorem actual_profile_momentum {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    momentum L (radius L E τ) (velocity L E τ)= -radius L E τ*radialPrime L E τ/L:=by
  unfold momentum
  rw [actual_gamma lp ep tp]
  unfold velocity timePrime
  have H:=h_pos lp (radius_pos lp ep tp)
  field_simp [lp.ne',(radius_pos lp ep tp).ne',show 1+h L (radius L E τ)*E≠0 by positivity] <;>ring

theorem actual_profile_EL {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    HasDerivAt (fun s=>momentum L (radius L E s) (velocity L E s))
      (timePrime L E τ*force L (radius L E τ) (velocity L E τ)) τ:=by
  have P:=radius_pos lp ep tp
  have B:=actual_branch_pos lp ep tp
  have R:=physical_radial_jet lp ep tp
  have R2:=radial_second_jet lp ep tp
  have U:HasDerivAt (velocity L E) (deriv (velocity L E) τ) τ:=(velocity_diff lp ep tp).hasDerivAt
  have H:HasDerivAt (fun s=>energy L (radius L E s) (velocity L E s)) 0 τ:=by
    apply (hasDerivAt_const τ E).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds tp] with s hs
    exact actual_falling_energy lp ep hs
  let D:= -(radialPrime L E τ*radialPrime L E τ+radius L E τ*radialSecond L E τ)/L
  have J:HasDerivAt (fun s=>momentum L (radius L E s) (velocity L E s)) D τ:=by
    apply ((R.mul R2).neg.div_const L).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds tp] with s hs
    rw [actual_profile_momentum lp ep hs]
    simp only [Pi.neg_apply,Pi.mul_apply]
    ring
  have En:=energy_to_EL lp P B (actual_velocity_neg lp ep tp).ne R U J H
  have E:radialPrime L E τ/velocity L E τ=timePrime L E τ:=by
    unfold velocity
    field_simp [(radialPrime_pos lp ep tp).ne',(timePrime_neg lp ep tp).ne]
  rw [E] at En
  rw [←En]
  exact J

#print axioms radial_second_jet
#print axioms actual_profile_EL
end AdS5CFT4.Moduli.FallingProbe
