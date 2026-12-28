import AdS5CFT4.Gauge.STUGrandZeroKernel
import AdS5CFT4.Gauge.STUGrandZeroBulk
import AdS5CFT4.Gauge.STUGrandZeroUVReadout
import AdS5CFT4.Gauge.STUGrandZeroHorizonRegular
/-! Actual parameter-tangent mode on the three-charge critical
hypersurface, at positive temperature and all positive x_i.
All original field derivatives, equations, boundary source and
regular horizon conditions are checked. A homogeneous stationary
tangent changes physical flux, so it is not merely a gauge change.
This construction makes no claim of a k≠0 dynamical QNM branch. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem actual_intensive_jets {K:ℝ}(hK:0<K){x z:Charge}(hx:∀i,0<x i)(Z:∀i,STUGrandZero.B x z i=0):
    (∀i,HasDerivAt (fun t=>chem (Q K (path x z t)) 1 (h K (path x z t)) i) 0 0)∧
    HasDerivAt (fun t=>2*Real.pi*Temp (Q K (path x z t)) 1 (h K (path x z t))) 0 0:=by
  have E:=Horizon.eventual_positive (z:=z) hx
  refine ⟨?_,?_⟩
  · intro i
    have D:=mu_jet K x z i
    rw [Z i,mul_zero,zero_div] at D
    exact D.congr_of_eventuallyEq (E.mono (fun t H=>actual_mu hK (fun k=>(H k).le) i))
  · have D:=Treadout K x z
    rw [Z 0,Z 1,Z 2] at D
    simp only [mul_zero,zero_div,add_zero] at D
    exact D.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=>actual_T hK (path x z t)))
theorem actual_charge_jet {K:ℝ}(hK:0<K){x z:Charge}(hx:∀i,0<x i)(i:Fin 3):
    HasDerivAt (fun t=>stateCharge (Q K (path x z t)) 1 (h K (path x z t)) i)
      (2*JDot K x z i) 0:=by
  have E:=Horizon.eventual_positive (z:=z) hx
  convert (charge_jet K x z i).congr_of_eventuallyEq (E.mono (fun t H=>actual_charge hK (fun k=>(H k).le) i)) using 1
  unfold JDot;ring
theorem actual_nontrivial_flux {K R:ℝ}(hK:0<K)(hR:0≤R){x z:Charge}(hx:∀i,0<x i)
    (T:0<STUGrandZero.D x)(N:z≠0):
    ∃i,deriv (fun t=>radialFlux (Q K (path x z t)) (M K) 1 (r K R (path x z t)) i) 0≠0:=by
  have E:=Horizon.eventual_positive (z:=z) hx
  by_contra H
  push_neg at H
  apply N
  apply charge_tangent_injective hK T
  intro i
  have F:(fun t=>radialFlux (Q K (path x z t)) (M K) 1 (r K R (path x z t)) i)=ᶠ[𝓝 (0:ℝ)]
      (fun t=> -charge K (path x z t) i):=by
    apply E.mono
    intro t P
    change radialFlux (Q K (path x z t)) (M K) 1 (r K R (path x z t)) i= -charge K (path x z t) i
    rw [physical_flux (L:=1) (by norm_num) (Horizon.r_pos hK hR _) (Q_nn K _) i,
      raw_charge hK (fun k=>(P k).le)]
    unfold charge
    norm_num;ring
  have W:=H i
  rw [F.deriv_eq] at W
  change deriv (-(fun t=>charge K (path x z t) i)) 0=0 at W
  rw [(charge_jet K x z i).neg.deriv] at W
  rw [(charge_jet K x z i).deriv]
  linarith
theorem actual_zero_sourceUV{K:ℝ}(hK:0<K){x z:Charge}(hx:∀i,0<x i)(Z:∀i,STUGrandZero.B x z i=0):
    Tendsto (fun u=>deriv (fun t=>u^2*xEF (Q K (path x z t)) 1 (1/u)) 0) (𝓝[>] 0) (𝓝 0)∧
    Tendsto (fun u=>deriv (fun t=>u^2*fEF (Q K (path x z t)) (M K) 1 (1/u)) 0) (𝓝[>] 0) (𝓝 0)∧
    (∀i,Tendsto (fun u=>deriv (fun t=>lX (Q K (path x z t)) i (1/u)) 0/u^2) (𝓝[>] 0)
      (𝓝 (qDot K x z 0/3+qDot K x z 1/3+qDot K x z 2/3-qDot K x z i)))∧
    (∀i,Tendsto (fun u=>deriv (fun t=>A0 (Q K (path x z t)) (M K) 1 (h K (path x z t)) i (1/u)) 0/u^2)
      (𝓝[>] 0) (𝓝 (-JDot K x z i))) :=by
  have E:=Horizon.eventual_positive (z:=z) hx
  refine ⟨?_,?_,?_,?_⟩
  · apply (vanishing_source (Xcoef_cont K x z)).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have F:(fun t=>u^2*xEF (Q K (path x z t)) 1 (1/u))=(fun t=>Xuv K u (path x z t)):=by
      funext t;exact (UV.actual_compact_metric K _ hu).1
    rw [F,(Xuv_jet K u x z).deriv]
  · apply (vanishing_source (Fcoef_cont K x z)).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have F:(fun t=>u^2*fEF (Q K (path x z t)) (M K) 1 (1/u))=(fun t=>Fuv K u (path x z t)):=by
      funext t;exact (UV.actual_compact_metric K _ hu).2.2
    rw [F,(Fuv_jet K u x z).deriv]
  · intro i
    apply (actual_scalar_VEV K x z i).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [show (fun t=>lX (Q K (path x z t)) i (1/u))=(fun t=>Suv K u (path x z t) i) by
      funext t;exact UV.actual_scalar K _ hu i]
  · intro i
    apply (actual_gauge_VEV K x z i (Z i)).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have F:(fun t=>A0 (Q K (path x z t)) (M K) 1 (h K (path x z t)) i (1/u))=ᶠ[𝓝 (0:ℝ)]
        (fun t=>Auv K u (path x z t) i):=
      E.mono (fun t H=>UV.actual_electric hK (fun k=>(H k).le) hu i)
    rw [F.deriv_eq]
theorem actual_critical_directions {K:ℝ}(hK:0<K){x:Charge}(hx:∀i,0<x i)
    (T:0<STUGrandZero.D x)(C:2-x 0^2-x 1^2-x 2^2+x 0^2*x 1^2*x 2^2=0):
    ∃z:Charge,z≠0∧(∀i,STUGrandZero.B x z i=0)∧
      (∀i,HasDerivAt (fun t=>chem (Q K (path x z t)) 1 (h K (path x z t)) i) 0 0)∧
      HasDerivAt (fun t=>2*Real.pi*Temp (Q K (path x z t)) 1 (h K (path x z t))) 0 0∧
      (∀R,0≤R→∃i,deriv (fun t=>radialFlux (Q K (path x z t)) (M K) 1
          (r K R (path x z t)) i) 0≠0) :=by
  obtain ⟨z,N,Z⟩:=(nonzero_kernel_iff x).mpr C
  obtain ⟨M,T0⟩:=actual_intensive_jets hK hx Z
  exact ⟨z,N,Z,M,T0,fun R hR=>actual_nontrivial_flux hK hR hx T N⟩
#print axioms actual_intensive_jets
#print axioms actual_nontrivial_flux
#print axioms actual_zero_sourceUV
#print axioms actual_critical_directions
end AdS5CFT4.Gauge.STUGrandZero
