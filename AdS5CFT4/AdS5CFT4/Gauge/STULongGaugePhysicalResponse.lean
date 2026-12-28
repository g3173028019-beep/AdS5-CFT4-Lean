import AdS5CFT4.Gauge.STULongUVScalarGauge
import AdS5CFT4.Gauge.STULongUVMaxwellRead
import AdS5CFT4.Gauge.STULongActualEvans
import AdS5CFT4.Gauge.STULongIngoingComplete
/-! Gauge-invariant finite parts and sources of each actual
positive-real-s ingoing analytic exterior branch. Current
finite parts here are dual electric axion amplitudes, with
their exact diffeomorphism correction; conversion to fully
renormalized stress/current tensors is a separate boundary
counterterm problem. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
theorem actual_uv_gauge_endpoints{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (u:ℝ→State15)(J:∀r:ℝ,h<r→HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r)
    {src:UVSources}{resp:UVResponses}
    (S:Tendsto (fun t=>uvSourceRead (uvPhysicalState u t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (R:Tendsto (uvFiniteResponse (uvPhysicalState u) src) (𝓝[>] (0:ℝ)) (𝓝 resp)):
    let y:=uvPhysicalState u
    let M:=horizonM Q h
    let p:=Complex.I*(k:ℂ)
    Tendsto (fun t:ℝ=>uvSound (physicalUV Q M t) (t:ℂ) s p (y t)) (𝓝[>] 0) (𝓝 (physicalSource s p src 0)) ∧
    (∀ i:N,Tendsto (fun t:ℝ=>uvMaxwellCurl Q M t (y t) i) (𝓝[>] 0) (𝓝 (src (i.addNat 5)))) ∧
    Tendsto (fun t:ℝ=>uvScalar (physicalUV Q M t) (y t) 0-(Real.log t:ℂ)*src 3) (𝓝[>] 0) (𝓝 (resp 0)) ∧
    Tendsto (fun t:ℝ=>uvScalar (physicalUV Q M t) (y t) 1-(Real.log t:ℂ)*src 4) (𝓝[>] 0) (𝓝 (resp 1)) ∧
    ∀i:N,Tendsto (fun t:ℝ=>uvAxion (physicalUV Q M t) (t:ℂ) p (y t) i-(Real.log t:ℂ)*src (i.addNat 5))
      (𝓝[>] 0) (𝓝 (resp (i.addNat 2)-(-2*(sqrt (M*Q i):ℝ):ℂ)/(2*p)*src 2)):=by
  dsimp only
  obtain ⟨C,δ,Cp,dp,_,G⟩:=actual_global_uv_growth hp qp temp hs hk u J
  have B:=actual_uv_t2_zero Cp.le dp (fun t ht=>G t ht.1 ht.2) 3
  have X:=actual_uv_scalar_finite_limit Q (horizonM Q h) B R
  exact ⟨actual_uv_sound_limit Q _ s _ S B,fun i=>actual_uv_maxwell_source_limit Q _ S i,
    X.1,X.2,fun i=>actual_uv_axion_finite_limit Q _ _ S B R i⟩
theorem actual_source_free_class_iff{Q:Charge}{h:ℝ}(hp:0<h){qp:∀i,0≤Q i}
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (B:IngoingBasis Q h qp s (k:ℂ)):
    sourceEvans B=0↔∃y u:ℝ→State15,AnalyticAt ℝ y 0∧
      (∀r:ℝ,h<r→u r≠0)∧
      (∀r:ℝ,h<r→HasDerivAt u (physSlope Q h qp s (k:ℂ) (r,u r)) r)∧
      (∃δ>0,EqOn u (frobState Q h s y) (Ioo h (h+δ)))∧
      ∃src:UVSources,Tendsto (fun t=>uvSourceRead (uvPhysicalState u t)) (𝓝[>] 0) (𝓝 src)∧
        physicalSource s (Complex.I*(k:ℂ)) src=0:=by
  constructor
  · intro H
    obtain ⟨c,cn,C,J,M,S,Z⟩:=actual_source_free_mode_of_zero hp temp hs hk B H
    exact ⟨horizonCombo B.y c,horizonCombo B.u c,ingoing_combo_analytic B c,C,J,⟨B.δ,B.δpos,M⟩,sourceCombo B c,S,Z⟩
  · rintro ⟨y,u,Y,un,J,⟨δ,dp,M⟩,src,S,Z⟩
    let c:=seedRead (y 0)
    have E:EqOn u (horizonCombo B.u c) (Ioi h):=actual_ingoing_class_complete hp temp hs hk B Y J dp M
    have V:∀ᶠ t in 𝓝[>] (0:ℝ),uvPhysicalState u t=uvPhysicalState (horizonCombo B.u c) t:=by
      filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hp)] with t ht
      have T:h<1/t:=(lt_one_div hp ht.1).mpr ht.2
      exact congrArg (uvHatFromStatic (t:ℂ)) (E T)
    have E2:src=sourceCombo B c:=tendsto_nhds_unique_of_eventuallyEq S
      (actual_combo_source_limit B c) (V.mono fun _ h=>congrArg uvSourceRead h)
    apply (source_evans_zero_iff B).mpr
    refine ⟨c,?_,E2 ▸ Z⟩
    intro CZ
    have H:=E (show h+1∈Ioi h by simp)
    rw [CZ,horizonCombo] at H
    simp at H
    exact un (h+1) (by linarith) H
#print axioms actual_uv_gauge_endpoints
#print axioms actual_source_free_class_iff
end AdS5CFT4.Gauge.STULongDual
