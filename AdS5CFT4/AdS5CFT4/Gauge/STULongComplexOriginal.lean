import AdS5CFT4.Gauge.STULongComplexFrequency
import AdS5CFT4.Gauge.STULongExteriorSolution
/-! Actual original coordinate reconstruction on the open
complex spectral half-planes. This extends the local existence
theorem without extrapolating to singular UV or horizon data. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
theorem reconstructed_complex_genuine{Q:Charge}{h r a b:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0)
    (u:ℝ→State15)(R:r∈Ioo a b)
    (J:∀t∈Ioo a b,HasDerivAt u (physSlope Q h qp s (k:ℂ) (t,u t)) t):
    GenuineAt (reconstructedProfile Q h qp s (k:ℂ) u) r:=by
  have U (i:Fin 15):HasDerivAt (fun t=>u t i) (physSlope Q h qp s (k:ℂ) (r,u r) i) r:=
    hasDerivAt_pi.mp (J r R) i
  have D: DifferentiableAt ℝ (fun t=>physSlope Q h qp s (k:ℂ) (t,u t)) r:=
    (actual_complex_phys_smooth hp hr qp temp s k hk hs (u r)).differentiableAt (by norm_num) |>.comp r
      (differentiableAt_id.prodMk (J r R).differentiableAt)
  have DD (i:Fin 15):DifferentiableAt ℝ (fun t=>deriv (fun z=>u z i) t) r:=by
    apply ((differentiableAt_pi.mp D) i).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds R] with t ht
    exact (hasDerivAt_pi.mp (J t ht) i).deriv
  refine ⟨(U 0).differentiableAt,(U 1).differentiableAt,(U 2).differentiableAt,DD 0,DD 1,DD 2,?_,?_,?_,
    (U 4).differentiableAt,?_,?_⟩
  · exact U 3
  · intro i;fin_cases i
    · exact U 5
    · exact U 7
    · change HasDerivAt (fun t=> -u t 5-u t 7) (-u r 6-u r 8) r
      exact ((U 5).neg.sub (U 7))
  · intro i;fin_cases i
    · exact U 9
    · exact U 11
    · exact U 13
  · intro i;fin_cases i
    · exact (U 6).differentiableAt
    · exact (U 8).differentiableAt
    · exact ((U 6).neg.sub (U 8)).differentiableAt
  · intro i;fin_cases i
    · exact (U 10).differentiableAt
    · exact (U 12).differentiableAt
    · exact (U 14).differentiableAt
theorem actual_complex_original_rows{Q:Charge}{h r:ℝ}(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(k:ℝ)(hk:k≠0)(hs:s.re≠0)(a:State15):
    ∃P:CoupledProfile,PhysicalProfile P Q h∧P.s=s∧P.k=(k:ℂ)∧
      profileState P r=a∧∃ε>0,ε<r-h∧∀t∈Ioo (r-ε) (r+ε),
        consAt P Q h t ∧ actualScalarCondition P t ∧ actualAxionCondition P t:=by
  obtain ⟨u,U,ε,ep,eh,J⟩:=actual_complex_local_state hp hr qp temp s k hk hs a
  let P:=reconstructedProfile Q h qp s (k:ℂ) u
  have E:PhysicalProfile P Q h:=reconstructed_physical hp qp temp _ _ u
  have S:profileState P=u:=reconstructed_state Q h qp _ _ u
  refine ⟨P,E,rfl,rfl,by rw [S,U],ε,ep,eh,?_⟩
  intro t ht
  have th:h<t:=by linarith [ht.1]
  have T (z:ℝ)(hz:z∈Ioo (r-ε) (r+ε)):GenuineAt P z:=
    reconstructed_complex_genuine hp (by linarith [hz.1]) qp temp s k hk hs u hz J
  have N:∀ᶠ z in 𝓝 t,GenuineAt P z:=by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
    exact T z hz
  have H:conDet (P.M t) (physicalBGJet Q (horizonM Q h) t) P.s (Complex.I*P.k)≠0:=by
    change conDet (safeBase Q (horizonM Q h) qp t) (physicalBGJet Q (horizonM Q h) t) s (Complex.I*(k:ℂ))≠0
    rw [actual_safe_base Q _ t qp (hp.trans th) (physical_ap hp th qp temp)]
    exact physical_complex_det hp th qp temp s k hk hs
  apply (state_equivalence E th hp qp (T t ht) N H).mpr
  rw [S,show stateOp P Q h t=physSlope Q h qp s (k:ℂ) (t,u t) from reconstructed_op hp th qp temp _ _ u]
  exact J t ht
#print axioms reconstructed_complex_genuine
#print axioms actual_complex_original_rows
end AdS5CFT4.Gauge.STULongDual
