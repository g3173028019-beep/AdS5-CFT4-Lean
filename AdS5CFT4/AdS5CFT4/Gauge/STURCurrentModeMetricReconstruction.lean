import AdS5CFT4.Gauge.STURCurrentModePhysical
/-! The original constrained metric shift is also excluded.
At nonzero growth frequency the Killing-Einstein momentum row
forces its derivative to vanish when the three physical Maxwell
fluctuations vanish. Actual zero boundary metric source then
removes the constant shift; no residual physical mode is counted. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Complex Filter Set Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUIncoherent AdS5CFT4.Gauge.STUCritical
open scoped Topology BigOperators

def metricCoeff(Q:Charge)(r:ℝ):ℝ:=gravCoeff (cRad Q r) (X Q r)

theorem metricCoeff_positive (Q:Charge){r:ℝ}(rp:0<r):0<metricCoeff Q r:=by
  unfold metricCoeff gravCoeff cRad X cEF xEF
  positivity [root_pos Q r]

/-- The exact original Killing-Einstein constraint in complex mode
notation. Its coefficients are the independently derived real
geometric Komar and Maxwell densities. -/
def momentumConstraint (Q:Charge)(M r:ℝ)(s dV:ℂ)(v:CVec):Prop:=
  s*(metricCoeff Q r:ℂ)*dV=
    -∑i:Fin 3,(STUIncoherent.density Q M r i:ℂ)*(s*v i)

theorem actual_constraint_readout {Q:Charge}{M r:ℝ}(rp:0<r){s dV:ℂ}(sn:s≠0)(v:CVec):
    momentumConstraint Q M r s dV v ↔
      dV= -∑i:Fin 3,(coefficient Q M r i:ℂ)*v i:=by
  have K:metricCoeff Q r≠0:=(metricCoeff_positive Q rp).ne'
  have X0:0<X Q r:=by unfold X xEF;positivity [root_pos Q r]
  have C0:0<cRad Q r:=by unfold cRad cEF;positivity [root_pos Q r]
  have D(i:Fin 3):STUIncoherent.density Q M r i=metricCoeff Q r*coefficient Q M r i:=by
    unfold STUIncoherent.density fluxD metricCoeff gravCoeff coefficient
    field_simp [X0.ne',C0.ne'] <;>ring
  unfold momentumConstraint
  simp_rw [D]
  constructor
  · intro E
    apply (mul_left_cancel₀ (mul_ne_zero sn (ofReal_ne_zero.mpr K)))
    rw [E]
    norm_num [Fin.sum_univ_three]
    push_cast;ring
  · rintro rfl
    norm_num [Fin.sum_univ_three]
    push_cast;ring

theorem actual_metric_zero {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)(hp:0<h)(sp:0<s.re)
    (V DV:ℝ→ℂ)
    (jet:∀r>h,HasDerivAt V (DV r) r)
    (constraint:∀r>h,momentumConstraint Q (horizonM Q h) r s (DV r) (m.A r))
    (source:Tendsto V atTop (𝓝 0))
    (A0:∀r>h,∀i:Fin 3,m.A r i=0):
    ∀r>h,V r=0:=by
  have sn:s≠0:=by intro E;rw [E,Complex.zero_re] at sp;exact (lt_irrefl _ sp)
  have d0:∀r>h,DV r=0:=by
    intro r hr
    rw [(actual_constraint_readout (hp.trans hr) sn (m.A r)).mp (constraint r hr)]
    simp [A0 r hr]
  have D:DifferentiableOn ℝ V (Ioi h):=fun r hr=>(jet r hr).differentiableAt.differentiableWithinAt
  obtain ⟨c,C⟩:=(isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi h).isPreconnected D
    (fun r hr=>(jet r hr).deriv.trans (d0 r hr)))
  have E:Tendsto V atTop (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop h] with r hr
    exact (C r hr).symm
  have h0:=tendsto_nhds_unique E source
  intro r hr
  exact (C r hr).trans h0

#print axioms actual_constraint_readout
#print axioms actual_metric_zero
end AdS5CFT4.Gauge.STURCurrentMode
