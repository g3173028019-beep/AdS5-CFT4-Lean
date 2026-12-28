import AdS5CFT4.SUSY.ComplexSpinEndpointHolomorphic
/-! Actual fixed-first-coordinate Lorentzian collinear inversion of the
BRR long-only correlator on its near-crossed endpoint, holomorphic in
Re h>0, with real-weight agreement with the previously verified integral.
External physical input: shifted long spectrum, true DO readout, radial
OPE absolute summability. No full spin inversion, Regge arc, protected
distribution or two-cross-ratio contour is asserted. -/
noncomputable section
namespace AdS5CFT4.SUSY.ComplexSpin
open Real Complex Set Filter MeasureTheory Blocks MarginalSpin PositiveLightcone PositiveCrossing CrossedDO
open scoped Topology Classical

def brRComplexInversion{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (a b:ℝ)(h:ℂ):ℂ:=
  ∫r,((brRPacket d W R).dDisc 4 a r/((1-r:ℝ):ℂ)^2)*seed 0 0 h ((1-r:ℝ):ℂ) ∂endpointMeasure (rho b)

lemma actual_complex_BRRCrossed_integrand_ae{ι:Type*}(d:ι→PrimaryDatum)
    (W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(S:InteriorSummable (allModes d))
    (a b:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(BA:b<a)(h:ℂ):
    ∀ᵐ r ∂endpointMeasure (rho b),
      ((brRPacket d W R).dDisc 4 a r/((1-r:ℝ):ℂ)^2)*seed 0 0 h ((1-r:ℝ):ℂ)=
        (endpointReference d a r:ℂ)*seed 0 0 h ((1-r:ℝ):ℂ):=by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have C:rho b<a:=(radial_le_source B).trans_lt BA
  have P:r∈UnitOpen:=⟨hr.1,(hr.2.trans_le (radial_le_source B)).trans B.2⟩
  rw [actual_reference_read d W R S a r A P (hr.2.trans C)]

theorem actual_complex_BRRCrossed_endpoint_inversion{ι:Type*}[Countable ι](d:ι→PrimaryDatum)
    (W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(S:InteriorSummable (allModes d))
    (a b:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(BA:b<a):
    DifferentiableOn ℂ (brRComplexInversion d W R a b) complexHalfPlane ∧
    (∀h:ℂ,0<h.re→Integrable (fun r=>((brRPacket d W R).dDisc 4 a r/((1-r:ℝ):ℂ)^2)*seed 0 0 h ((1-r:ℝ):ℂ)) (endpointMeasure (rho b))):=by
  have Q:=actual_BRRCrossed_endpoint_reference d W R S a b A B BA
  constructor
  · apply (actual_complex_endpoint_inversion_holomorphic Q).congr
    intro h _
    unfold brRComplexInversion complexEndpointInversion
    exact integral_congr_ae (actual_complex_BRRCrossed_integrand_ae d W R S a b A B BA h)
  · intro h H
    exact (actual_complex_endpoint_inversion_sum Q h H).1.congr
      ((actual_complex_BRRCrossed_integrand_ae d W R S a b A B BA h).mono fun r hr=>hr.symm)

theorem actual_complex_BRRCrossed_real_branch{ι:Type*}[Countable ι](d:ι→PrimaryDatum)
    (W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(S:InteriorSummable (allModes d))
    (a b h:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(BA:b<a)(H:0<h):
    brRComplexInversion d W R a b (h:ℂ)=
      ((∫r,physicalEndpointIntegrand d W R h a r ∂endpointMeasure (rho b):ℝ):ℂ):=by
  unfold brRComplexInversion
  have E:(∫r,(physicalEndpointIntegrand d W R h a r:ℂ) ∂endpointMeasure (rho b))=
      ((∫r,physicalEndpointIntegrand d W R h a r ∂endpointMeasure (rho b):ℝ):ℂ):=integral_ofReal (𝕜:=ℂ)
  rw [←E]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have C:rho b<a:=(radial_le_source B).trans_lt BA
  have P:r∈UnitOpen:=⟨hr.1,(hr.2.trans_le (radial_le_source B)).trans B.2⟩
  have Z:1-r∈UnitOpen:=⟨by linarith [P.2],by linarith [P.1]⟩
  rw [←actual_lc_seed h (1-r) H Z,actual_BRRCrossed_long_dDisc d W R S a r A P (hr.2.trans C)]
  unfold physicalEndpointIntegrand endpointKernel
  rw [actual_BRRCrossed_long_dDisc d W R S a r A P (hr.2.trans C),Complex.ofReal_re]
  push_cast
  ring

#print axioms actual_complex_BRRCrossed_endpoint_inversion
#print axioms actual_complex_BRRCrossed_real_branch
end AdS5CFT4.SUSY.ComplexSpin
