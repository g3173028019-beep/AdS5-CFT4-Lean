import AdS5CFT4.SUSY.BRREndpointAtomIntegral
import AdS5CFT4.SUSY.BRREndpointPositiveSum
/-! Actual near-bar-z=1 collinear inversion integral of the interacting
BRR crossed long sector at fixed z. The full positive dDisc spectral
sum is normally convergent on the separated interior, and the
uniform integrated long-atom bound proves absolute endpoint
convergence without a uniform long twist gap above two. No protected
identity/contact term, other endpoint, Regge arc or complete
Lorentzian inversion contour is included. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Complex Set Filter MeasureTheory MarginalSpin PositiveLightcone PositiveCrossing
open scoped Topology Classical

def physicalEndpointIntegrand{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (h a r:ℝ):ℝ:=endpointKernel h r*((brRPacket d W R).dDisc 4 a r).re

lemma actual_endpoint_atom_sum{ι:Type*}(d:ι→PrimaryDatum)(S:InteriorSummable (allModes d))
    (h a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen):
    Summable (fun i=>endpointAtom (d i) h a r):=by
  have E:=((actual_brR_dDisc_spectral_summable d S a r A P).mul_left (brRFactor a r)).mul_right (endpointKernel h r)
  apply E.congr
  intro i
  unfold endpointAtom
  ring

theorem actual_endpoint_integrand_read{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (S:InteriorSummable (allModes d))(h a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen)(RA:r<a):
    physicalEndpointIntegrand d W R h a r=∑'i,endpointAtom (d i) h a r:=by
  unfold physicalEndpointIntegrand
  rw [actual_BRRCrossed_long_dDisc d W R S a r A P RA,Complex.ofReal_re,←tsum_mul_left,←tsum_mul_left]
  apply tsum_congr
  intro i
  unfold endpointAtom
  ring

theorem actual_BRRCrossed_long_endpoint_inversion{ι:Type*}[Countable ι](d:ι→PrimaryDatum)
    (W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(S:InteriorSummable (allModes d))
    (h a b:ℝ)(H:0<h)(A:a∈UnitOpen)(B:b∈UnitOpen)(BA:b<a):
    Integrable (physicalEndpointIntegrand d W R h a) (endpointMeasure (rho b)) ∧
      (∫r,physicalEndpointIntegrand d W R h a r ∂endpointMeasure (rho b))=
        ∑'i,∫r,endpointAtom (d i) h a r ∂endpointMeasure (rho b) ∧
      0≤∫r,physicalEndpointIntegrand d W R h a r ∂endpointMeasure (rho b) ∧
      (∫r,physicalEndpointIntegrand d W R h a r ∂endpointMeasure (rho b))≤
        endpointConst h a (rho b)*endpointMassBound (rho b)*lcSum (allModes d) b a:=by
  let c:=rho b
  have C:c∈UnitOpen:=⟨radial_pos B.1 B.2,(radial_le_source B).trans_lt B.2⟩
  have CA:c<a:=(radial_le_source B).trans_lt BA
  let f(i:ι):ℝ→ℝ:=endpointAtom (d i) h a
  have I(i:ι):Integrable (f i) (endpointMeasure c):=
    (actual_endpoint_atom_integral (d i) (actual_single_primary_summable d S i) h a b H A B (W i)).1
  have U(i:ι):(∫r,‖f i r‖ ∂endpointMeasure c)≤endpointConst h a c*endpointMassBound c*primaryBlock (d i) b a:=
    (actual_endpoint_atom_integral (d i) (actual_single_primary_summable d S i) h a b H A B (W i)).2
  have S0:Summable (fun i=>primaryBlock (d i) b a):=by
    simpa using (actual_primary_mask_sum d S (fun _=>True) b a B A).1
  have J:Summable (fun i=>∫r,‖f i r‖ ∂endpointMeasure c):=
    (S0.mul_left (endpointConst h a c*endpointMassBound c)).of_nonneg_of_le
      (fun _=>integral_nonneg (fun _=>norm_nonneg _)) U
  have P:∀ᵐ r ∂endpointMeasure c,∀i,0≤f i r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr i
    exact actual_endpoint_atom_nonneg (d i) h a r H A ⟨hr.1,hr.2.trans C.2⟩
  have Q:∀ᵐ r ∂endpointMeasure c,Summable (fun i=>f i r):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact actual_endpoint_atom_sum d S h a r A ⟨hr.1,hr.2.trans C.2⟩
  have M(i:ι):Measurable (f i):=actual_endpoint_atom_measurable _ h a
  have E:∀ᵐ r ∂endpointMeasure c,physicalEndpointIntegrand d W R h a r=∑'i,f i r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact actual_endpoint_integrand_read d W R S h a r A ⟨hr.1,hr.2.trans C.2⟩ (hr.2.trans CA)
  have IN:=actual_integrable_positive_tsum (endpointMeasure c) f M I P Q J
  have Rsum:(∫r,physicalEndpointIntegrand d W R h a r ∂endpointMeasure c)=∑'i,∫r,f i r ∂endpointMeasure c:=by
    rw [integral_congr_ae E]
    exact (integral_tsum_of_summable_integral_norm I J).symm
  refine ⟨IN.congr (E.mono fun r hr=>hr.symm),Rsum,?_,?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [E,P] with r hr hp
    rw [hr]
    exact tsum_nonneg hp
  · rw [Rsum,actual_brR_all_primary_sum d S b a B A,←tsum_mul_left]
    have F:Summable (fun i=>∫r,f i r ∂endpointMeasure c):=
      J.of_norm_bounded (fun i=>norm_integral_le_integral_norm _)
    apply F.tsum_le_tsum _ (S0.mul_left (endpointConst h a c*endpointMassBound c))
    intro i
    have I0:∀ᵐ r ∂endpointMeasure c,0≤f i r:=P.mono fun r hr=>hr i
    have T:(∫r,f i r ∂endpointMeasure c)=∫r,‖f i r‖ ∂endpointMeasure c:=by
      apply integral_congr_ae
      filter_upwards [I0] with r hr
      exact (Real.norm_of_nonneg hr).symm
    rw [T]
    exact U i

#print axioms actual_endpoint_integrand_read
#print axioms actual_BRRCrossed_long_endpoint_inversion
end AdS5CFT4.SUSY.CrossedDO
