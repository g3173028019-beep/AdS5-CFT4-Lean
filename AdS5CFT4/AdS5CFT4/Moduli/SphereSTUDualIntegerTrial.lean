import AdS5CFT4.Moduli.SphereSTUDualLimit
/-! The trial sequence can even use integer allowed angular
labels J, once the independently measured D3 flux prefactor N
is restored. This is a statement about classical admissible
configurations at such labels, not quantization of radial states. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUDualProbe
open Real SphereSTUOne Filter Set
open scoped Topology

def integerRadius(N:ℕ)(q h:ℝ)(J:ℕ):ℝ:=
  sqrt ((J:ℝ)/N-shift 1 q h)
theorem integer_radius_tendsto{N:ℕ}(Np:0<N)(q h:ℝ):
    Tendsto (integerRadius N q h) atTop atTop:=by
  have D:Tendsto (fun J:ℕ=>(J:ℝ)/N-shift 1 q h) atTop atTop:=
    tendsto_atTop_add_const_right atTop (-shift 1 q h)
      (tendsto_natCast_atTop_atTop.atTop_div_const (by exact_mod_cast Np))
  exact tendsto_sqrt_atTop.comp D

theorem actual_integer_charge{N:ℕ}(Np:0<N)(q h:ℝ):
    ∀ᶠ J:ℕ in atTop,(N:ℝ)*trialCharge q h (integerRadius N q h J)=(J:ℝ):=by
  have D:Tendsto (fun J:ℕ=>(J:ℝ)/N-shift 1 q h) atTop atTop:=
    tendsto_atTop_add_const_right atTop (-shift 1 q h)
      (tendsto_natCast_atTop_atTop.atTop_div_const (by exact_mod_cast Np))
  filter_upwards [(tendsto_atTop.mp D 0)] with J H
  unfold trialCharge integerRadius
  rw [sq_sqrt H]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast Np.ne'] <;>ring

theorem integer_charge_runaway{N:ℕ}(Np:0<N){q h:ℝ}(qp:1<q)(hp:0<h):
    Tendsto (fun J:ℕ=>(N:ℝ)*trialEnergy q h (integerRadius N q h J)) atTop atBot:=by
  exact ((probe_runaway qp hp).comp (integer_radius_tendsto Np q h)).const_mul_atBot (by exact_mod_cast Np)

#print axioms actual_integer_charge
#print axioms integer_charge_runaway
end AdS5CFT4.Moduli.SphereSTUDualProbe
