import AdS5CFT4.Gauge.FluidHorizonEntropy
import AdS5CFT4.Gauge.FluidHorizonArea
/-! Join the original first-gradient EF graph and actual screen
separation data. The geometric Jacobi equation, Einstein R_ll=0,
smooth event-horizon branch identification and slow gradient input
are explicit. With those conditions, the actual derivative of the
Gram area, not an invented entropy function, has the hydrodynamic
coefficient 2η σ²/T. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidHorizon
open Real Filter Matrix
open scoped Topology BigOperators
theorem actual_horizon_area_production {H A G:ℝ}(hp:0<H)(ap:0<A)(gp:0<G)
    (B:Ax→ℝ)(M:Ax→Sp→ℝ)(C:Ax→Sp→Sp→ℝ→ℝ)(C0:Sp→Sp→ℝ)(CD:Ax→Sp→Sp→ℝ)
    (D:∀μ i j,HasDerivAt (C μ i j) (CD μ i j) 0)(E:∀i j,C 0 i j 0=C0 i j)
    (I:∀j:Ax,stressDiv H A B M j=0)
    (J Jdot K:ℝ→ℝ→Mat)(DD ED Curv:ℝ→Mat)(κ:ℝ→ℝ)
    (J1:∀e:ℝ,e≠0→MatJet (J e) (Jdot e 0) 0)
    (K1:∀e:ℝ,e≠0→MatJet (K e) (ED e) 0)
    (J2:∀e:ℝ,e≠0→MatJet (Jdot e) (DD e) 0)
    (invR:∀e:ℝ,e≠0→∀t:ℝ,J e t*K e t=1)(invL:∀e:ℝ,e≠0→K e 0*J e 0=1)
    (positiveScreen:∀e:ℝ,e≠0→0<(J e 0).det)
    (Jacobi:∀e:ℝ,e≠0→DD e=κ e • Jdot e 0-Curv e*J e 0)
    (vacuum:∀e:ℝ,e≠0→(Curv e).trace=0)
    (matched:∀e:ℝ,e≠0→∀i j,(opticalMap (Jdot e) (K e) 0) i j=mixedOptical H e B M C C0 i j)
    (K0:Tendsto κ Puncture (𝓝 (2*H)))
    (slow:Tendsto (fun e=>deriv (fun t=>(opticalMap (Jdot e) (K e) t).trace) 0/e^2) Puncture (𝓝 0))
    (area0:Tendsto (fun e=>transportedArea G (J e) 0) Puncture (𝓝 (Moduli.Black.horizonEntropy 1 H G))):
    Tendsto (fun e=>deriv (transportedArea G (J e)) 0/e^2) Puncture
      (𝓝 (2*HotShear.viscosity 1 H G*normSq M/Moduli.Black.hawkingT 1 H)):=by
  let F:ℝ→Mat:=fun e i j=>mixedOptical H e B M C C0 i j
  have M0(e:ℝ)(en:e≠0):opticalMap (Jdot e) (K e) 0=F e:=by ext i j;exact matched e en i j
  have ray:∀ᶠ e in Puncture,deriv (fun t=>(opticalMap (Jdot e) (K e) t).trace) 0=
      κ e*(F e).trace-(F e*F e).trace:=by
    filter_upwards [self_mem_nhdsWithin] with e en
    have N:e≠0:=en
    have R:=(actual_Raychaudhuri (J1 e N) (K1 e N) (J2 e N) (invR e N) (invL e N) (Jacobi e N)).deriv
    rwa [M0 e N,vacuum e N,sub_zero] at R
  have T:=actual_fluid_entropy_production hp ap gp B M C C0 CD D E I κ
    (fun e=>deriv (fun t=>(opticalMap (Jdot e) (K e) t).trace) 0)
    (fun e=>transportedArea G (J e) 0) K0 slow area0 ray
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with e en
  have N:e≠0:=en
  rw [(actual_area_rate (G:=G) (J1 e N) (positiveScreen e N) (invL e N)).deriv,M0 e N]
#print axioms actual_horizon_area_production
end AdS5CFT4.Gauge.FluidHorizon
