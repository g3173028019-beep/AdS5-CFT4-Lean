import AdS5CFT4.Gauge.STULongFuchsReconstruct
import AdS5CFT4.Gauge.STULongComplexOriginal
/-! Actual original equations in a full punctured analytic
horizon band, not only their residue or a truncated expansion.
The physical analytic amplitudes have six arbitrary independent
matter values at the original horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
open AdS5CFT4.Gauge.FuchsTaylor
theorem actual_frob_horizon_state{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    {s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:Fin 6→ℂ):
    ∃y:ℝ→State15,AnalyticAt ℝ y 0∧y 0=physicalSeed Q h s (k:ℂ) a∧∃δ>0,
      ∀r∈Ioo h (h+δ),
        HasDerivAt (frobState Q h s y) (physSlope Q h qp s (k:ℂ) (r,frobState Q h s y r)) r:=by
  obtain ⟨y,dy,H,V,δ,δp,E⟩:=actual_analytic_horizon_mode hp qp temp hs hk a
  refine ⟨y,H,V,δ,δp,?_⟩
  intro r R
  have J:=E (r-h) (sub_pos.mpr R.1) (by linarith [R.2])
  have F:=J.2
  rw [show h+(r-h)=r by ring] at F
  exact actual_frob_state_d hp R.1 qp temp hs hk J.1 F
theorem actual_frob_original_rows{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    {s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:Fin 6→ℂ):
    ∃y:ℝ→State15,AnalyticAt ℝ y 0∧y 0=physicalSeed Q h s (k:ℂ) a∧
      ∃P:CoupledProfile,PhysicalProfile P Q h∧P.s=s∧P.k=(k:ℂ)∧
      profileState P=frobState Q h s y∧∃δ>0,∀r∈Ioo h (h+δ),
        consAt P Q h r∧actualScalarCondition P r∧actualAxionCondition P r:=by
  obtain ⟨y,H,V,δ,δp,J⟩:=actual_frob_horizon_state hp qp temp hs hk a
  let u:=frobState Q h s y
  let P:=reconstructedProfile Q h qp s (k:ℂ) u
  have E:PhysicalProfile P Q h:=reconstructed_physical hp qp temp _ _ u
  have S:profileState P=u:=reconstructed_state Q h qp _ _ u
  refine ⟨y,H,V,P,E,rfl,rfl,S,δ,δp,?_⟩
  intro r R
  have T (t:ℝ)(ht:t∈Ioo h (h+δ)):GenuineAt P t:=
    reconstructed_complex_genuine hp ht.1 qp temp s k hk hs.ne' u ht J
  have N:∀ᶠ t in 𝓝 r,GenuineAt P t:=by
    filter_upwards [isOpen_Ioo.mem_nhds R] with t ht
    exact T t ht
  have ND:conDet (P.M r) (physicalBGJet Q (horizonM Q h) r) P.s (Complex.I*P.k)≠0:=by
    change conDet (safeBase Q (horizonM Q h) qp r) (physicalBGJet Q (horizonM Q h) r) s (Complex.I*(k:ℂ))≠0
    rw [actual_safe_base Q _ r qp (hp.trans R.1) (physical_ap hp R.1 qp temp)]
    exact physical_complex_det hp R.1 qp temp s k hk hs.ne'
  apply (state_equivalence E R.1 hp qp (T r R) N ND).mpr
  rw [S,show stateOp P Q h r=physSlope Q h qp s (k:ℂ) (r,u r) from reconstructed_op hp R.1 qp temp _ _ u]
  exact J r R
#print axioms actual_frob_horizon_state
#print axioms actual_frob_original_rows
end AdS5CFT4.Gauge.STULongDual
