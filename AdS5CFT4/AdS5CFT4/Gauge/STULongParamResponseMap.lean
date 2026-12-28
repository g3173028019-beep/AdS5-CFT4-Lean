import AdS5CFT4.Gauge.STULongParamAnyBasis
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter Matrix AdS5CFT4.Moduli.STU
open scoped Topology
theorem param_response_map_continuousAt
    (B:(q:ParamQ)→IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4)
    (CM:Continuous (fun q=>sourceMatrix (B q)))(CR:Continuous (fun q=>finiteResponseMatrix (B q)))
    {q0:ParamQ}(H:sourceEvans (B q0)≠0)(j:Dirichlet6):
    ContinuousAt (fun q=>finiteResponseMap (B q) j) q0:=by
  have D:(sourceMatrix (B q0)).det≠0:=H
  have A:ContinuousAt Ring.inverse (sourceMatrix (B q0)).det:=by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ D
  have CI:ContinuousAt (fun x:Matrix (Fin 6) (Fin 6) ℂ=>x⁻¹) (sourceMatrix (B q0)):=continuousAt_matrix_inv _ A
  have I0:ContinuousAt (fun q=>(sourceMatrix (B q))⁻¹) q0:=
    CI.comp (f:=fun q:ParamQ=>sourceMatrix (B q)) (CM.continuousAt (x:=q0))
  have M1:Continuous (fun p:Matrix (Fin 6) (Fin 6) ℂ × Dirichlet6=>p.1 *ᵥ p.2):=
    continuous_fst.matrix_mulVec continuous_snd
  have J0:ContinuousAt (fun _:ParamQ=>j) q0:=continuousAt_const
  have C1:ContinuousAt (fun q=>(sourceMatrix (B q))⁻¹ *ᵥ j) q0:=
    (M1.continuousAt (x:=((sourceMatrix (B q0))⁻¹,j))).comp (f:=fun x:ParamQ=>((sourceMatrix (B x))⁻¹,j)) (I0.prodMk J0)
  have M2:Continuous (fun p:Matrix (Fin 5) (Fin 6) ℂ × Dirichlet6=>p.1 *ᵥ p.2):=
    continuous_fst.matrix_mulVec continuous_snd
  exact (M2.continuousAt (x:=(finiteResponseMatrix (B q0),(sourceMatrix (B q0))⁻¹ *ᵥ j))).comp (f:=fun x:ParamQ=>(finiteResponseMatrix (B x),(sourceMatrix (B x))⁻¹ *ᵥ j)) ((CR.continuousAt (x:=q0)).prodMk C1)
theorem actual_continuous_response_neighborhood:
    ∃ε:ℝ,0<ε∧∃B:(q:ParamQ)→IngoingBasis (paramQ q) 1 (param_charge_pos q) 2 4,
      ∀q:ParamQ,q.val<ε→sourceEvans (B q)≠0∧∀j:Dirichlet6,
        ContinuousAt (fun x=>finiteResponseMap (B x) j) q:=by
  obtain ⟨ε,ep,N⟩:=actual_small_unequal_any_basis
  obtain ⟨B,C,_,R⟩:=actual_param_response_basis
  refine ⟨ε,ep,B,?_⟩
  intro q Q
  have H:=N q Q (B q)
  exact ⟨H,fun j=>param_response_map_continuousAt B C R H j⟩
#print axioms param_response_map_continuousAt
#print axioms actual_continuous_response_neighborhood
end AdS5CFT4.Gauge.STULongDual
