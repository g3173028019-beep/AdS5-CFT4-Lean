import AdS5CFT4.Moduli.D3FallingProbeEnergy

/-! Exact positive proper-time profile on the inward, nonzero-energy
zero-angular-momentum branch. τ measures proper distance in time
OUT from the tip (physical falling proper time is decreasing τ).
The time embedding derivative is written with that orientation. -/
noncomputable section
namespace AdS5CFT4.Moduli.FallingProbe
open Real Filter

def radius4(L E τ:ℝ):ℝ:=4*E*L^3*τ+8*E*L^2*τ^2
def radius(L E τ:ℝ):ℝ:=sqrt (sqrt (radius4 L E τ))
def radialPrime(L E τ:ℝ):ℝ:=(E*L^3+4*E*L^2*τ)/(radius L E τ)^3
def timePrime(L E τ:ℝ):ℝ:= -L/(radius L E τ)*(1+h L (radius L E τ)*E)
def velocity(L E τ:ℝ):ℝ:=radialPrime L E τ/timePrime L E τ

theorem r4_pos {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):0<radius4 L E τ:=by unfold radius4;positivity
theorem radius_pos {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):0<radius L E τ:=
    sqrt_pos.mpr (sqrt_pos.mpr (r4_pos lp ep tp))
theorem radius_sq {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    radius L E τ^2=sqrt (radius4 L E τ):=by unfold radius;rw [sq_sqrt (sqrt_nonneg _)]
theorem literal_radius4 {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    radius L E τ^4=radius4 L E τ:=by rw [show radius L E τ^4=(radius L E τ^2)^2 by ring,radius_sq lp ep tp,sq_sqrt (r4_pos lp ep tp).le]

theorem radius4_jet(L E τ:ℝ):
    HasDerivAt (radius4 L E) (4*E*L^3+16*E*L^2*τ) τ:=by
  unfold radius4
  convert (((hasDerivAt_id τ).const_mul (4*E*L^3)).add ((hasDerivAt_pow 2 τ).const_mul (8*E*L^2))) using 1
  · rfl
  · ring

theorem physical_radial_jet {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    HasDerivAt (radius L E) (radialPrime L E τ) τ:=by
  have A:=r4_pos lp ep tp
  have J:=((radius4_jet L E τ).sqrt A.ne').sqrt (sqrt_pos.mpr A).ne'
  apply J.congr_deriv
  unfold radialPrime
  rw [←radius_sq lp ep tp,sqrt_sq (radius_pos lp ep tp).le]
  change _=(E*L^3+4*E*L^2*τ)/(radius L E τ)^3
  field_simp [(radius_pos lp ep tp).ne']
  ring

theorem physical_radial_speed_sq {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    (radialPrime L E τ)^2=L^2/(radius L E τ)^2*(2*E+h L (radius L E τ)*E^2):=by
  unfold radialPrime h
  field_simp [(radius_pos lp ep tp).ne']
  have Q:=literal_radius4 lp ep tp
  unfold radius4 at Q
  linear_combination -2*Q

theorem timePrime_neg {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):timePrime L E τ<0:=by
  unfold timePrime
  have P:=radius_pos lp ep tp
  have H:=h_pos lp P
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos lp) P) (by positivity)

theorem radialPrime_pos {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):0<radialPrime L E τ:=by
  unfold radialPrime
  exact div_pos (by positivity) (pow_pos (radius_pos lp ep tp) 3)

theorem actual_velocity_neg {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):velocity L E τ<0:=
    div_neg_of_pos_of_neg (radialPrime_pos lp ep tp) (timePrime_neg lp ep tp)

theorem physical_velocity_sq {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    velocity L E τ^2=(2*E+h L (radius L E τ)*E^2)/(1+h L (radius L E τ)*E)^2:=by
  have P:=radius_pos lp ep tp
  have H:=h_pos lp P
  unfold velocity timePrime
  rw [div_pow,physical_radial_speed_sq lp ep tp]
  field_simp [lp.ne',P.ne',show 1+h L (radius L E τ)*E≠0 by positivity] <;>ring

theorem actual_branch {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    branch L (radius L E τ) (velocity L E τ)=(1+h L (radius L E τ)*E)⁻¹^2:=by
  have P:=radius_pos lp ep tp
  have H:=h_pos lp P
  unfold branch
  rw [physical_velocity_sq lp ep tp]
  field_simp [show 1+h L (radius L E τ)*E≠0 by positivity]
  ring

theorem actual_branch_pos {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    0<branch L (radius L E τ) (velocity L E τ):=by
  rw [actual_branch lp ep tp]
  have H:=h_pos lp (radius_pos lp ep tp)
  positivity

theorem actual_gamma {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    γ L (radius L E τ) (velocity L E τ)=1+h L (radius L E τ)*E:=by
  unfold γ
  rw [actual_branch lp ep tp,sqrt_sq (by positivity [h_pos lp (radius_pos lp ep tp)]),inv_inv]

theorem actual_falling_energy {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    energy L (radius L E τ) (velocity L E τ)=E:=by
  have H:=h_pos lp (radius_pos lp ep tp)
  rw [true_energy lp (radius_pos lp ep tp) (actual_branch_pos lp ep tp),actual_gamma lp ep tp]
  field_simp [H.ne']
  ring

#print axioms physical_radial_jet
#print axioms actual_falling_energy
end AdS5CFT4.Moduli.FallingProbe
