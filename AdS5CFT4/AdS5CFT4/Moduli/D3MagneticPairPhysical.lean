import AdS5CFT4.Moduli.D3MagneticPairLimit
import AdS5CFT4.Moduli.CoulombMultiPhotonQuartic
/-! Absolute IIB static massless exchange normalization and
independently derived finite-color W proper-time coefficient.
The asymptotically flat massless approximation holds in its
long-separation regime; this coefficient comparison does not
identify that regime with the decoupling limit or prove
all-coupling/string-level nonrenormalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair
open Real Set Filter MeasureTheory
open scoped Topology

def kappaSq(gs α:ℝ):ℝ:=(2*π)^7*gs^2*α^4/2
def Green6(r:ℝ):ℝ:=1/(4*π^3*r^4)

theorem absolute_D3_exchange_normal {gs α:ℝ}(gp:0<gs)(ap:0<α):
    kappaSq gs α*(Probe4.tension3 gs α)^2=π:=by
  unfold kappaSq Probe4.tension3
  field_simp [gp.ne',ap.ne',Real.pi_ne_zero]
  <;>ring

theorem literal_radial_green_derivative {r:ℝ}(rp:0<r):
    HasDerivAt Green6 (-1/(π^3*r^5)) r:=by
  unfold Green6
  have R:HasDerivAt (fun x:ℝ=>4*π^3*x^4) (16*π^3*r^3) r:=by
    apply (((hasDerivAt_id' r).pow 4).const_mul (4*π^3)).congr_deriv
    ring
  have J:HasDerivAt (fun x:ℝ=>1/(4*π^3*x^4)) _ r:=
    (hasDerivAt_const r (1:ℝ)).fun_div R (by positivity : 4*π^3*r^4≠0)
  apply J.congr_deriv
  field_simp [Real.pi_ne_zero,rp.ne']
  <;>ring

/-- The actual six-dimensional radial flux, with measured area
of unit S⁵ = π³ in the previous geometry, fixes the point source
normalization to minus one in the chosen Green convention. -/
theorem actual_green_flux {r:ℝ}(rp:0<r):
    π^3*r^5*deriv Green6 r= -1:=by
  rw [(literal_radial_green_derivative rp).deriv]
  field_simp [Real.pi_ne_zero,rp.ne']

theorem actual_measured_green_flux {r:ℝ}(rp:0<r):
    (∫ _:FiveSphere, r^5*deriv Green6 r ∂sphereMeasure) = -1:=by
  rw [integral_const,fiveSphere_area,smul_eq_mul]
  rw [←mul_assoc]
  exact actual_green_flux rp

def interactionL(gs α r f g:ℝ):ℝ:=
    kappaSq gs α*(Probe4.tension3 gs α)^2*Green6 r*exchangeCoeff f g

theorem actual_force_sign {gs α r f g:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)(hne:f≠g):
    ∃ F:ℝ, HasDerivAt (fun r=>interactionL gs α r f g) F r ∧ F<0:=by
  have J:HasDerivAt (fun r=>interactionL gs α r f g)
      (π*(-1/(π^3*r^5))*exchangeCoeff f g) r:=by
    unfold interactionL
    rw [show kappaSq gs α*(Probe4.tension3 gs α)^2=π from absolute_D3_exchange_normal gp ap]
    exact (((literal_radial_green_derivative rp).const_mul π).mul_const (exchangeCoeff f g))
  exact ⟨_,J,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pi_pos
    (div_neg_of_neg_of_pos (by norm_num : -(1:ℝ)<0) (by positivity))) (magnetic_attraction hne)⟩

/-- Interaction contribution to the Lorentzian effective
lagrangian (negative of static potential). Dimensionless DBI
magnetic flux = 2πα′ B, stretched-root mass M = r/(2πα′). -/
def physicalPair(gs α M A B t:ℝ):ℝ:=
    interactionL gs α (2*π*α*M) (t*(2*π*α*A)) (t*(2*π*α*B))

theorem absolute_pair_quartic {gs α M:ℝ}(gp:0<gs)(ap:0<α)(Mp:0<M)(A B:ℝ):
    Tendsto (fun t=>physicalPair gs α M A B t/t^4) (𝓝[≠] 0)
      (𝓝 ((A-B)^4/(16*π^2*M^4))):=by
  let C:=π*Green6 (2*π*α*M)
  have H:=((actual_exchange_quartic (2*π*α*A) (2*π*α*B)).const_mul C)
  have E:C*((2*π*α*A-2*π*α*B)^4/4)=(A-B)^4/(16*π^2*M^4):=by
    unfold C Green6
    field_simp [Real.pi_ne_zero,ap.ne',Mp.ne']
    <;>ring
  rw [E] at H
  apply H.congr'
  filter_upwards [] with t
  unfold physicalPair interactionL C
  rw [absolute_D3_exchange_normal gp ap]
  ring

theorem actual_gravity_W_agreement {gs α M:ℝ}(gp:0<gs)(ap:0<α)(Mp:0<M)(A B:ℝ):
    Tendsto (fun t=>(physicalPair gs α M A B t-Schwinger.singleRoot M (t*(A-B)))/t^4)
      (𝓝[≠] 0) (𝓝 0):=by
  have H:=(absolute_pair_quartic gp ap Mp A B).sub (MultiPhoton.scaled_root_quartic Mp (A-B))
  simp only [sub_self] at H
  simpa only [sub_div] using H

#print axioms absolute_D3_exchange_normal
#print axioms actual_green_flux
#print axioms actual_force_sign
#print axioms absolute_pair_quartic
#print axioms actual_gravity_W_agreement
end AdS5CFT4.Moduli.MagneticPair
