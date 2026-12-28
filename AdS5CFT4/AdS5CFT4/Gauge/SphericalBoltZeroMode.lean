import AdS5CFT4.Gauge.SphericalBoltSmooth
import AdS5CFT4.Gauge.SphericalBoltThermo
/-! Assemble the physical turning mode: genuine smooth transverse
disk jet, nonzero horizon-sphere area/energy variation,
zero boundary metric variation in the common bolt-angle chart,
and exact linearized Einstein residual of the spherical family.
A boundary-trivial diffeomorphism cannot change the original
renormalized energy (standard conserved-charge gauge invariance).
This endpoint supplies a true static tangent, not the full
gauge-fixed TT spectrum or a nonlinear negative-mode eigenfunction. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalBolt
open Real Set Filter
open AdS5CFT4.Moduli.Global (excessEnergy areaEntropy)
open AdS5CFT4.Moduli.Black.Ix
open scoped Topology
theorem actual_spherical_turning_mode {L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(C:L^2=2*h^2):
    HasDerivAt (beta L) 0 h ∧
    (∀x y U V:ℝ,HasDerivAt (fun t=>cartMetric L t x y U V) (deltaCart L h x y U V) h ∧
      ContDiffAt ℝ ⊤ (fun p:ℝ×ℝ=>deltaCart L h p.1 p.2 U V) (x,y)) ∧
    (∀ρ>0,∀a b:AdS5CFT4.Moduli.Black.Ix,HasDerivAt (fun t=>polarResidual L t ρ a b) 0 h) ∧
    Tendsto (fun z:ℝ=>deriv (fun t=>L^2*B L t (1/z^2)) h) (𝓝[>] 0) (𝓝 0)∧
    Tendsto (fun z:ℝ=>deriv (fun t:ℝ=>L^2*(1+t^2*z^2)) h) (𝓝[>] 0) (𝓝 0)∧
    0<deriv (excessEnergy L G) h∧0<deriv (areaEntropy G) h:=by
  exact ⟨actual_fixed_beta lp hp C,
    fun x y U V=>⟨actual_cart_parameter lp hp x y U V,actual_smooth_perturbation lp hp x y U V⟩,
    fun ρ rp a b=>actual_bolt_tangent_Einstein lp hp rp a b,
    actual_UV_zero_time_source lp hp C,actual_UV_zero_sphere_source L h,
    (actual_turning_energy lp gp hp C).2,
    by rw [(actual_area_jet (G:=G) hp).deriv];positivity⟩
#print axioms actual_spherical_turning_mode
end AdS5CFT4.Gauge.SphericalBolt
