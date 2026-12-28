import AdS5CFT4.Moduli.CoulombMovingF1Geometry
import AdS5CFT4.Moduli.CoulombDecayString
/-! The actual rigid stretched-string action has canonical relativistic
momentum and energy, including the independent full multi-center
metric warp cancellation. This is a classical parallel boost of
the static string, not a full quantization of probe fluctuations. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingF1
open Real Filter Set MeasureTheory StaticForce
open scoped Topology

def rigidLag(m v:ℝ):ℝ:= -m*sqrt (1-v^2)
def rigidMomentum(m v:ℝ):ℝ:=m*v/sqrt (1-v^2)
def rigidEnergy(m v:ℝ):ℝ:=v*rigidMomentum m v-rigidLag m v

theorem rigid_lag_jet(m:ℝ){v:ℝ}(vp:v^2<1):
    HasDerivAt (rigidLag m) (rigidMomentum m v) v:=by
  have V:0<1-v^2:=sub_pos.mpr vp
  have J:=(((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_pow 2 v)).sqrt V.ne').const_mul (-m)
  apply J.congr_deriv
  unfold rigidMomentum
  norm_num
  field_simp [(sqrt_pos.mpr V).ne'] <;>ring

theorem energy_exact(m:ℝ){v:ℝ}(vp:v^2<1):
    rigidEnergy m v=m/sqrt (1-v^2):=by
  unfold rigidEnergy rigidMomentum rigidLag
  have V:0<1-v^2:=sub_pos.mpr vp
  field_simp [(sqrt_pos.mpr V).ne']
  rw [sq_sqrt V.le]
  ring

theorem independent_mass_shell(m:ℝ){v:ℝ}(vp:v^2<1):
    rigidEnergy m v^2-rigidMomentum m v^2=m^2:=by
  rw [energy_exact m vp]
  unfold rigidMomentum
  have V:0<1-v^2:=sub_pos.mpr vp
  field_simp [(sqrt_pos.mpr V).ne']
  rw [sq_sqrt V.le]

theorem actual_action_jet(α:ℝ){v:ℝ}(vp:v^2<1)(H:ℝ→ℝ)(a b:D3Transverse)
    (hH:∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1),0<H s):
    HasDerivAt (fun v=>movingLag α H v a b) (rigidMomentum (stringTension α*‖b-a‖) v) v:=by
  apply (rigid_lag_jet (stringTension α*‖b-a‖) vp).congr_of_eventuallyEq
  have ev:∀ᶠ t in 𝓝 v,t^2<1:=(continuous_id.pow 2).continuousAt.eventually (Iio_mem_nhds vp)
  filter_upwards [ev] with t ht
  exact (actual_rigid_action α t ht.le H a b hH)

theorem actual_multicenter_boost {N:ℕ}(Np:0<N){g gs α h:ℝ}
    (gp:0<g)(gsp:0<gs)(ap:0<α)(h0:0≤h)(x:Positions N){a b:Fin N}
    (sep:point x a≠point x b){v:ℝ}(vp:v^2<1):
    let X:=scaledPositions g x
    let P:=fun i=>branePosition α (X i)
    let H:=fun s:ℝ=>multiWarp h P (fun _=>d3Charge gs α 1) (AffineMap.lineMap (P a) (P b) s)
    let L:=fun t=>movingLag α H t (P a) (P b)
    HasDerivAt L (rigidMomentum (physicalMass g x a b) v) v ∧
    L v=rigidLag (physicalMass g x a b) v ∧
    (v*deriv L v-L v)^2-(deriv L v)^2=(physicalMass g x a b)^2:=by
  dsimp only
  let P:=fun i:Fin N=>branePosition α (scaledPositions g x i)
  let H:=fun s:ℝ=>multiWarp h P (fun _=>d3Charge gs α 1) (AffineMap.lineMap (P a) (P b) s)
  have mass:stringTension α*‖P b-P a‖=physicalMass g x a b:=open_string_mass ap (scaledPositions g x) a b
  have ab:P a≠P b:=by
    intro E
    have p:=physical_root_mass_pos gp x sep
    rw [E,sub_self,norm_zero,mul_zero] at mass
    exact p.ne' mass.symm
  have hH:∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1),0<H s:=
    ae_restrict_of_ae ((line_avoids_sources_ae P ab).mono
      (fun t ht=>multiWarp_positive Np h0 P (fun _=>d3Charge gs α 1)
        (fun _=>d3Charge_positive gsp ap Nat.zero_lt_one) _ ht))
  have J:=actual_action_jet α vp H (P a) (P b) hH
  have L:=actual_rigid_action α v vp.le H (P a) (P b) hH
  rw [mass] at J L
  change HasDerivAt (fun t=>movingLag α H t (P a) (P b)) _ _ ∧
      movingLag α H v (P a) (P b)=_ ∧
      (v*deriv (fun t=>movingLag α H t (P a) (P b)) v-movingLag α H v (P a) (P b))^2-
      (deriv (fun t=>movingLag α H t (P a) (P b)) v)^2=_
  refine ⟨J,L,?_⟩
  rw [J.deriv,L]
  exact independent_mass_shell _ vp

#print axioms actual_action_jet
#print axioms independent_mass_shell
#print axioms actual_multicenter_boost
end AdS5CFT4.Moduli.MovingF1
