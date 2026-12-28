import AdS5CFT4.SUSY.ComplexSpinGaussSeed
import AdS5CFT4.SUSY.BRREndpointInversion
/-! Positive physical BRR endpoint reference measure with the original
Lorentzian dDisc and inversion Jacobian. At h=1 the exact Gauss seed is
-log r, so actual real inversion provides the required logarithmic L¹
majorant for complex h, without a uniform gap above the shortening wall. -/
noncomputable section
namespace AdS5CFT4.SUSY.ComplexSpin
open Real Complex Set Filter MeasureTheory MarginalSpin PositiveLightcone PositiveCrossing CrossedDO
open scoped Topology Classical

def endpointReference{ι:Type*}(d:ι→PrimaryDatum)(a r:ℝ):ℝ:=
  brRFactor a r*(∑'i,brRPhase (d i)*primaryBlock (d i) r a)/(1-r)^2

lemma actual_reference_measurable{ι:Type*}[Countable ι](d:ι→PrimaryDatum)(a:ℝ):Measurable (endpointReference d a):=by
  have F:Measurable (fun r=>∑'i,brRPhase (d i)*primaryBlock (d i) r a):=by
    apply Measurable.tsum
    intro i
    exact (actual_primaryBlock_measurable (d i) a).const_mul _
  unfold endpointReference brRFactor
  fun_prop

lemma actual_reference_nonneg{ι:Type*}(d:ι→PrimaryDatum)(a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen):
    0≤endpointReference d a r:=by
  unfold endpointReference brRFactor
  apply div_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun i=>mul_nonneg (actual_brRPhase_nonneg _) (primaryBlock_nonneg _ r a P A))) (sq_nonneg _)

theorem actual_reference_read{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)(R:∀i,DOBlockRead (d i))
    (S:InteriorSummable (allModes d))(a r:ℝ)(A:a∈UnitOpen)(P:r∈UnitOpen)(RA:r<a):
    ((endpointReference d a r:ℝ):ℂ)=(brRPacket d W R).dDisc 4 a r/((1-r:ℝ):ℂ)^2:=by
  rw [actual_BRRCrossed_long_dDisc d W R S a r A P RA]
  unfold endpointReference
  push_cast
  ring

structure LogEndpointInput(c:ℝ)(w:ℝ→ℝ):Prop where
  range:c∈UnitOpen
  measurable:Measurable w
  positive:∀ᵐ r ∂endpointMeasure c,0≤w r
  mass:Integrable w (endpointMeasure c)
  logmass:Integrable (fun r=>w r*(-Real.log r)/(1-r)) (endpointMeasure c)

theorem actual_BRRCrossed_endpoint_reference{ι:Type*}[Countable ι](d:ι→PrimaryDatum)
    (W:ShiftedLong d)(R:∀i,DOBlockRead (d i))(S:InteriorSummable (allModes d))
    (a b:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(BA:b<a):
    LogEndpointInput (rho b) (endpointReference d a):=by
  let c:=rho b
  let w:=endpointReference d a
  have C:c∈UnitOpen:=⟨radial_pos B.1 B.2,(radial_le_source B).trans_lt B.2⟩
  have CA:c<a:=(radial_le_source B).trans_lt BA
  have M:Measurable w:=actual_reference_measurable d a
  have P:∀ᵐ r ∂endpointMeasure c,0≤w r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact actual_reference_nonneg d a r A ⟨hr.1,hr.2.trans C.2⟩
  have K:∀ᵐ r ∂endpointMeasure c,physicalEndpointIntegrand d W R 1 a r=w r*(-Real.log r):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have U:r∈UnitOpen:=⟨hr.1,hr.2.trans C.2⟩
    have Z:1-r∈UnitOpen:=⟨by linarith [U.2],by linarith [U.1]⟩
    unfold physicalEndpointIntegrand endpointKernel
    rw [actual_BRRCrossed_long_dDisc d W R S a r A U (hr.2.trans CA),Complex.ofReal_re,
      actual_lc_unit_seed (1-r) Z]
    dsimp only [w]
    unfold endpointReference
    rw [show 1-(1-r)=r by ring]
    ring
  have L:Integrable (fun r=>w r*(-Real.log r)) (endpointMeasure c):=
    (actual_BRRCrossed_long_endpoint_inversion d W R S 1 a b (by norm_num) A B BA).1.congr K
  have D:0< -Real.log c:=neg_pos.mpr (Real.log_neg C.1 C.2)
  have MW:Integrable w (endpointMeasure c):=by
    apply (L.const_mul ((-Real.log c)⁻¹)).mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo,P] with r hr hp
    rw [Real.norm_of_nonneg hp]
    have J:-Real.log c≤ -Real.log r:=neg_le_neg (Real.log_le_log hr.1 hr.2.le)
    calc
      _= ((-Real.log c)⁻¹)*(w r*(-Real.log c)):=by field_simp [show Real.log c≠0 by linarith]
      _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left J hp) (inv_nonneg.mpr D.le)
  have ML:Integrable (fun r=>w r*(-Real.log r)/(1-r)) (endpointMeasure c):=by
    have J:Measurable (fun r=>w r*(-Real.log r)/(1-r)):=by fun_prop
    apply (L.const_mul ((1-c)⁻¹)).mono' J.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo,P] with r hr hp
    have U:0<1-r:=sub_pos.mpr (hr.2.trans C.2)
    have V:0<1-c:=sub_pos.mpr C.2
    have T:0≤w r*(-Real.log r):=mul_nonneg hp (neg_nonneg.mpr (Real.log_nonpos hr.1.le (hr.2.trans C.2).le))
    rw [Real.norm_of_nonneg (div_nonneg T U.le),div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ V (by linarith [hr.2.le])) T
  exact ⟨C,M,P,MW,ML⟩

#print axioms actual_BRRCrossed_endpoint_reference
end AdS5CFT4.SUSY.ComplexSpin
