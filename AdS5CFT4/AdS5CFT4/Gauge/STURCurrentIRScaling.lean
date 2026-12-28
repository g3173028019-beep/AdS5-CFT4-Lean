import AdS5CFT4.Gauge.STURCurrentIRSpectrum
/-! True near-horizon scaling of the original Maxwell/metric
constraint radial coefficients, with t=timeScale τ/e and r=h+eρ.
The physical frequency scales by e/timeScale. The resulting
two-dimensional kinetic norm p2_i is the independent normalization
used in the canonical rank-one mass matrix. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentIR
open Real Filter Set AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STUIncoherent
open scoped Topology

theorem radial_throat_map (h:ℝ){ρ:ℝ}(rp:0<ρ):
    Tendsto (fun e:ℝ=>h+e*ρ) (𝓝[>] (0:ℝ)) (𝓝[>] h):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:ContinuousAt (fun e:ℝ=>h+e*ρ) 0:=by fun_prop
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with e (ep:0<e)
    exact lt_add_of_pos_right _ (mul_pos ep rp)

theorem scaled_radial_weight {Q:Charge}{h ρ:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(rp:0<ρ)(i:Fin 3):
    Tendsto (fun e=>kinetic Q (horizonM Q h) (h+e*ρ) i/e^2)
      (𝓝[>] (0:ℝ)) (𝓝 (p2 Q h i*ρ^2)):=by
  have E:=((actual_p2_limit hp qp ext i).comp (radial_throat_map h rp)).mul_const (ρ^2)
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with e (ep:0<e)
  simp only [Function.comp_apply,add_sub_cancel_left]
  field_simp [ep.ne',rp.ne'] <;>ring

theorem timeScale_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<timeScale Q h:=
  div_pos (c0_positive Q hp) (f2_positive hp qp)

theorem scaled_temporal_weight {Q:Charge}{h ρ:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(rp:0<ρ)(i:Fin 3):
    Tendsto (fun e=>e^2/timeScale Q h^2*(STUIncoherent.alpha Q (h+e*ρ) i)^2/
        kinetic Q (horizonM Q h) (h+e*ρ) i)
      (𝓝[>] (0:ℝ)) (𝓝 (p2 Q h i/ρ^2)):=by
  have C:=timeScale_positive hp qp
  have P:=p2_positive hp qp i
  have E:=((actual_w2_limit hp qp ext i).comp (radial_throat_map h rp)).div_const (timeScale Q h^2*ρ^2)
  have L:w2 Q h i/(timeScale Q h^2*ρ^2)=p2 Q h i/ρ^2:=by
    have A:=actual_time_ratio hp qp i
    have B: w2 Q h i=timeScale Q h^2*p2 Q h i:=(div_eq_iff P.ne').mp A
    rw [B];field_simp [C.ne',rp.ne'] <;>ring
  rw [L] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with e (ep:0<e)
  simp only [Function.comp_apply,add_sub_cancel_left]
  field_simp [rp.ne',C.ne'] <;>ring

theorem scaled_mass_weight {Q:Charge}{h ρ:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(rp:0<ρ):
    Tendsto (fun e=>4*horizonM Q h*(h+e*ρ)/P Q (h+e*ρ))
      (𝓝[>] (0:ℝ)) (𝓝 (m0 Q h)):=by
  have C:ContinuousAt (fun r=>4*horizonM Q h*r/P Q r) h:=by
    exact (show ContinuousAt (fun r=>4*horizonM Q h*r) h from by fun_prop).div
      (P_jet hp qp).continuousAt (Ppos hp qp).ne'
  exact C.tendsto.comp ((radial_throat_map h rp).mono_right nhdsWithin_le_nhds)

#print axioms scaled_radial_weight
#print axioms scaled_temporal_weight
#print axioms scaled_mass_weight
end AdS5CFT4.Gauge.STURCurrentIR
