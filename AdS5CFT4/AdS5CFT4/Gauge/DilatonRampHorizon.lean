import AdS5CFT4.Gauge.DilatonRampHeating
import AdS5CFT4.Gauge.FluidHorizonEntropy
/-! Independently compute the genuine scalar Killing-energy flux
in the fixed neutral EF metric with the ramp's actual derivatives,
then the selected leading Einstein–dilaton horizon focusing term.
Matter backreaction is second-gradient and constrained by the
trace-reversed Einstein equation; no arbitrary finite drive solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatonRamp
open Real Filter Matrix AdS5CFT4.Moduli AdS5CFT4.Gauge
open scoped Topology BigOperators
abbrev Idx:=Fin 5
def gradient(H ε v r:ℝ):Idx→ℝ:=
    ![deriv (fun t=>field H ε t r) v,deriv (field H ε v) r,0,0,0]
def kineticFlux(H G ε v r:ℝ):ℝ:=
    sqrt (-(VaidyaKG.g 1 (H^4) r).det)*
      (∑j:Idx,VaidyaKG.gi 1 (H^4) r 1 j*gradient H ε v r j)*
        gradient H ε v r 0/(16*π*G)
theorem actual_gradient {H r:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    gradient H ε v r=![ε,ε*V H r,0,0,0]:=by
  unfold gradient
  rw [(actual_field_derivatives hp rp ε v).1.deriv,(actual_field_derivatives hp rp ε v).2.deriv]
theorem actual_killing_flux {H r G:ℝ}(hp:0<H)(rp:0<r)(ε v:ℝ):
    kineticFlux H G ε v r=H^3*ε^2/(16*π*G):=by
  unfold kineticFlux
  rw [VaidyaKG.actual_volume (by norm_num:0<(1:ℝ)) rp,VaidyaKG.actual_gi,actual_gradient hp rp]
  norm_num [Fin.sum_univ_succ,VaidyaKG.weight]
  have E:=actual_flux_factor hp rp
  calc
    _=ε^2*(r^3*(1+Vaidya.f 1 (H^4) r*V H r))/(16*π*G):=by ring
    _=_:=by rw [E];ring
theorem boundary_horizon_flux_match {H G:ℝ}(hp:0<H)(gp:0<G)(ε v:ℝ):
    kineticFlux H G ε v H=injection H G ε:=by
  rw [actual_killing_flux hp hp,(positive_work hp gp ε).1]
  ring
/-- Actual source on the trace-reversed Einstein equation,
R_{μν}=−4g_{μν}+∂_μφ∂_νφ/2.  The Vaidya coordinate order
v,r,x,y,z and actual horizon null generator ∂v are retained. -/
def traceReversedSource(H ε v r:ℝ)(i j:Idx):ℝ:=
    -4*VaidyaKG.g 1 (H^4) r i j+gradient H ε v r i*gradient H ε v r j/2
theorem actual_horizon_null_matter {H:ℝ}(hp:0<H)(ε v:ℝ):
    VaidyaKG.g 1 (H^4) H 0 0=0∧traceReversedSource H ε v H 0 0=ε^2/2:=by
  have F:Vaidya.f 1 (H^4) H=0:=by unfold Vaidya.f;field_simp [hp.ne'];ring
  unfold traceReversedSource
  rw [VaidyaKG.actual_g,actual_gradient hp hp]
  norm_num [F,pow_two]
theorem matter_ray_expansion {H:ℝ}(hp:0<H)(F:ℝ→FluidHorizon.Mat)(κ transport:ℝ→ℝ)
    (S:∀i j:FluidHorizon.Sp,Tendsto (fun e=>F e i j/e) FluidHorizon.Puncture (𝓝 0))
    (K:Tendsto κ FluidHorizon.Puncture (𝓝 (2*H)))
    (slow:Tendsto (fun e=>transport e/e^2) FluidHorizon.Puncture (𝓝 0))
    (ray:∀ᶠ e in FluidHorizon.Puncture,transport e=κ e*(F e).trace-(F e*F e).trace-e^2/2):
    Tendsto (fun e=>(F e).trace/e^2) FluidHorizon.Puncture (𝓝 (1/(4*H))):=by
  let M:FluidHorizon.Ax→FluidHorizon.Sp→ℝ:=fun _ _=>0
  have S':∀i j:FluidHorizon.Sp,Tendsto (fun e=>F e i j/e) FluidHorizon.Puncture (𝓝 (FluidHorizon.shear M i j)):=by
    intro i j;simpa [M,FluidHorizon.shear,FluidHorizon.expansion] using S i j
  have Q:=FluidHorizon.actual_optical_square_limit F M S'
  have Z:FluidHorizon.normSq M=0:=by simp [FluidHorizon.normSq,FluidHorizon.shear,FluidHorizon.expansion,M]
  rw [Z] at Q
  have C:2*H≠0:=by positivity
  have T:=((Q.add slow).add_const (1/2:ℝ)).div K C
  have E:((0:ℝ)+0+1/2)/(2*H)=1/(4*H):=by ring
  rw [E] at T
  apply T.congr'
  filter_upwards [ray,K.eventually_ne C,self_mem_nhdsWithin] with e R N en
  have N0:e≠0:=en
  change (((F e*F e).trace/e^2+transport e/e^2+1/2)/κ e)=(F e).trace/e^2
  rw [R]
  field_simp [N,N0]
  <;>ring
theorem actual_horizon_dilaton_entropy {H G:ℝ}(hp:0<H)(gp:0<G)(F:ℝ→FluidHorizon.Mat)(κ transport volume:ℝ→ℝ)
    (S:∀i j:FluidHorizon.Sp,Tendsto (fun e=>F e i j/e) FluidHorizon.Puncture (𝓝 0))
    (K:Tendsto κ FluidHorizon.Puncture (𝓝 (2*H)))
    (slow:Tendsto (fun e=>transport e/e^2) FluidHorizon.Puncture (𝓝 0))
    (area0:Tendsto volume FluidHorizon.Puncture (𝓝 (Black.horizonEntropy 1 H G)))
    (ray:∀ᶠ e in FluidHorizon.Puncture,transport e=κ e*(F e).trace-(F e*F e).trace-traceReversedSource H e 0 H 0 0):
    Tendsto (fun e=>volume e*(F e).trace/e^2) FluidHorizon.Puncture (𝓝 (injection H G 1/Black.hawkingT 1 H)):=by
  have R:∀ᶠ e in FluidHorizon.Puncture,transport e=κ e*(F e).trace-(F e*F e).trace-e^2/2:=by
    filter_upwards [ray] with e P
    rwa [(actual_horizon_null_matter hp e 0).2] at P
  have T:=area0.mul (matter_ray_expansion hp F κ transport S K slow R)
  have E:Black.horizonEntropy 1 H G*(1/(4*H))=injection H G 1/Black.hawkingT 1 H:=by
    rw [Black.horizon_entropy_exact (by norm_num :0<(1:ℝ)) hp,(positive_work hp gp 1).1]
    unfold Black.hawkingT
    field_simp [gp.ne',hp.ne',pi_ne_zero];ring
  rw [E] at T
  exact T.congr (fun e=>by ring)
#print axioms actual_killing_flux
#print axioms actual_horizon_dilaton_entropy
end AdS5CFT4.Gauge.DilatonRamp
