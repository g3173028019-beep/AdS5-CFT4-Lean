import AdS5CFT4.Localization.CommutingShellVariational
/-! # Selected continuum shell radius, independently variational
The candidate uniform round-shell energy follows from the
quadratic confinement and measured one-angle logarithmic
interaction. With rescaled eigenvalues x/√N its unique dilation
minimum is R=1/√2. The one-point mean-field potential on this
shell is independently minimized at exactly the same radius.
Global existence/uniqueness and finite-N convergence of the
interacting eigenvalue gas are not inferred.
-/
open Real
noncomputable section
namespace AdS5CFT4.Localization.CommutingShellEnergy
open CommutingShellLogJet CommutingShellVariational

def radius:ℝ:=sqrt (1/2)
def dilationEnergy(R:ℝ):ℝ:=R^2-log R-avg 1
def radialEnergy(R r:ℝ):ℝ:=r^2-2*(log R+avg (r/R))
theorem radius_pos:0<radius:=by unfold radius;positivity
theorem radius_sq:radius^2=1/2:=sq_sqrt (by norm_num)
theorem energy_gap{R:ℝ}(R0:0<R):
    dilationEnergy R-dilationEnergy radius=(2*R^2-1-log (2*R^2))/2:=by
  have P:0<(2:ℝ):=by norm_num
  have Q:=sq_pos_of_pos R0
  have E:=log_mul P.ne' Q.ne'
  rw [log_pow] at E
  have B:=log_mul P.ne' (sq_pos_of_pos radius_pos).ne'
  rw [radius_sq,show (2:ℝ)*(1/2)=1 by norm_num,log_one] at B
  have L:log (1/2:ℝ)=2*log radius:=by
    rw [←radius_sq,log_pow];ring
  unfold dilationEnergy
  rw [L] at B
  rw [E,radius_sq]
  linarith only [B]
theorem unique_dilation{R:ℝ}(R0:0<R)(N:R≠radius):dilationEnergy radius<dilationEnergy R:=by
  have H:0<2*R^2:=by positivity
  have E:2*R^2≠1:=by
    intro J
    have T:R^2-radius^2=0:=by rw [radius_sq];linarith
    have F:(R-radius)*(R+radius)=0:=by nlinarith only [T]
    exact N (sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_right (by positivity [radius_pos])))
  have L:=log_lt_sub_one_of_pos H E
  have G:=energy_gap R0
  linarith only [L,G]

theorem radial_rewrite(r:ℝ):radialEnergy radius r=potential (r/radius)-2*log radius:=by
  unfold radialEnergy potential
  have E:((r/radius)^2)/2=r^2:=by
    rw [div_pow,radius_sq];ring
  rw [E];ring
theorem selected_radial_min{r:ℝ}(R0:0≤r)(N:r≠radius):
    radialEnergy radius radius<radialEnergy radius r:=by
  rw [radial_rewrite,radial_rewrite,div_self radius_pos.ne']
  exact sub_lt_sub_right (unique_radial_min (div_nonneg R0 radius_pos.le) (by intro H;apply N;exact (div_eq_one_iff_eq radius_pos.ne').mp H)) _
theorem unscaled_radius{n:ℝ}(N:0≤n):sqrt n*radius=sqrt (n/2):=by
  unfold radius;rw [←sqrt_mul N,show n*(1/2)=n/2 by ring]
#print axioms unique_dilation
#print axioms selected_radial_min
#print axioms unscaled_radius
end AdS5CFT4.Localization.CommutingShellEnergy
