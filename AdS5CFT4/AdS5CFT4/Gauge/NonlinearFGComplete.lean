import AdS5CFT4.Gauge.NonlinearFGVolume
import AdS5CFT4.Gauge.NonlinearFGSigmaLimit
import AdS5CFT4.Gauge.NonlinearFGTangentialLimit
import AdS5CFT4.Gauge.NonlinearFGQuadraticLimit
/-! Independent actual local nonlinear 5d Einstein-upper-half-
plane FG four-derivative log bridge. Original radial and
tangential Ricci geometry, true metric log jet/inverse and
determinant, true nonlinear source contractions, and actual
on-shell Einstein trace are separate measured components.
Assume controlled higher-order FG remainders, intrinsic Ricci
continuity, and a local solution to the displayed physical
Einstein-sigma equations. No global nonlinear filling theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter Set
open AdS5CFT4.Gauge.GravitonCubic (I M)
open scoped Topology
theorem actual_radial_constraint_from_sigma(h k ell:M){u v:RadialScalar}(vp:0<v.s)
    (rem:ℝ→ℝ)(R:Tendsto rem (𝓝[>] (0:ℝ)) (𝓝 0))
    (E:∀ᶠ z in 𝓝[>] (0:ℝ),scaledRic h k ell z=radialMatter u v z+rem z):
    ell.trace=0∧-4*k.trace+(h*h).trace=2*(u.a^2+v.a^2)/v.s^2:=by
  let m:=2*(u.a^2+v.a^2)/v.s^2
  let r:=fun z=>radialMatter u v z-m+rem z
  have P:Tendsto r (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [m,r] using ((actual_radial_matter (u:=u) vp).sub_const m).add R
  apply actual_forced_radial_trace h k ell m r P
  filter_upwards [E] with z e
  unfold r
  linarith
theorem actual_tangential_constraint_from_sigma(h k ell Ric0:M)(Ric:ℝ→M)
    (Rc:Tendsto Ric (𝓝[>] (0:ℝ)) (𝓝 Ric0))
    (b:ℝ)(p q:I→ℝ)
    (E:Tendsto (fun z=>tangentialExcess z (gPath h k ell z) (gInv h k ell z) (gD h k ell z)
      (gDD h k ell z) (Ric z)) (𝓝[>] (0:ℝ)) (𝓝 ((1/2:ℝ)•sourceStress b p q))):
    Ric0+(2:ℝ)•h+h.trace•1=(1/2:ℝ)•sourceStress b p q:=
  tendsto_nhds_unique (actual_tangential_FG_limit h k ell Ric0 Ric Rc) E
theorem actual_nonlinear_volume_and_log {h k ell Ric0:M}(Ric:ℝ→M)
    (Rc:Tendsto Ric (𝓝[>] (0:ℝ)) (𝓝 Ric0))
    {u v:RadialScalar}(vp:0<v.s)
    (rem:ℝ→ℝ)(R:Tendsto rem (𝓝[>] (0:ℝ)) (𝓝 0))
    (Er:∀ᶠ z in 𝓝[>] (0:ℝ),scaledRic h k ell z=radialMatter u v z+rem z)
    (Et:Tendsto (fun z=>tangentialExcess z (gPath h k ell z) (gInv h k ell z) (gD h k ell z)
      (gDD h k ell z) (Ric z)) (𝓝[>] (0:ℝ)) (𝓝 ((1/2:ℝ)•sourceStress v.s u.p v.p)))
    (LA LB:ℝ→ℝ)(dA dB:ℝ)
    (A:Tendsto LA (𝓝[>] (0:ℝ)) (𝓝 (-4*u.a+dA)))
    (B:Tendsto LB (𝓝[>] (0:ℝ)) (𝓝 (-4*v.a+dB)))
    (Ea:∀ᶠ z in 𝓝[>] (0:ℝ),LA z+sigmaTermA h k ell u v z=0)
    (Eb:∀ᶠ z in 𝓝[>] (0:ℝ),LB z+sigmaTermB h k ell u v z=0):
    ell.trace=0∧
    Tendsto (fun z=>(volume h k ell z-1-z^2*h.trace/2)/z^4) (𝓝[>] (0:ℝ))
      (𝓝 (-logEnergy Ric0 v.s dA dB u.p v.p/32)):=by
  have ⟨L,Rad⟩:=actual_radial_constraint_from_sigma h k ell vp rem R Er
  have E2:=actual_tangential_constraint_from_sigma h k ell Ric0 Ric Rc v.s u.p v.p Et
  have ⟨Ua,Va⟩:=actual_sigma_coefficient_limits h k ell vp LA LB dA dB A B Ea Eb
  have Ua0: -4*u.a+tensionA v.s dA u.p v.p=0:=by rw [Ua];ring
  have Va0: -4*v.a+tensionB v.s dB u.p v.p=0:=by rw [Va];ring
  have T:=actual_v4_trace vp E2 Rad Ua0 Va0
  exact ⟨L,T ▸ true_volume_second_limit h k ell L⟩
theorem actual_nonlinear_on_shell_log {L G e:ℝ}{h k ell Ric0:M}{u v:RadialScalar}{dA dB:ℝ}
    (V:Tendsto (fun z=>(volume h k ell z-1-z^2*h.trace/2)/z^4) (𝓝[>] (0:ℝ))
        (𝓝 (-logEnergy Ric0 v.s dA dB u.p v.p/32))):
    Tendsto (fun z=>(-L^3/(2*π*G))*(volume h k ell z-1-z^2*h.trace/2)/z^4)
      (𝓝[>] (0:ℝ)) (𝓝 (L^3/(64*π*G)*logEnergy Ric0 v.s dA dB u.p v.p)):=by
  convert V.const_mul (-L^3/(2*π*G)) using 1
  · funext z;ring
  · ring
#print axioms actual_radial_constraint_from_sigma
#print axioms actual_tangential_constraint_from_sigma
#print axioms actual_nonlinear_volume_and_log
#print axioms actual_nonlinear_on_shell_log
end AdS5CFT4.Gauge.NonlinearFG
