import AdS5CFT4.SUSY.CollinearCauchyReferenceInverse
import AdS5CFT4.SUSY.ComplexSpinBRRInversion
/-! Physical inverse of the genuine BRR long-only collinear endpoint
inversion: two independently measured crossing data at fixed a,b with
all positive integer half-weight integrals equal have equal original
Lorentzian dDisc almost everywhere on 0<r<rho(b). No common spectrum,
family matching, minimum twist gap, equal degeneracy, or full CFT
four-point reconstruction is postulated. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearCauchy
open Real Complex Set Filter MeasureTheory MarginalSpin PositiveLightcone PositiveCrossing CrossedDO ComplexSpin
open scoped Topology Classical

lemma actual_physical_collinear_moment_read{ι:Type*}(d:ι→PrimaryDatum)(W:ShiftedLong d)
    (R:∀i,DOBlockRead (d i))(S:InteriorSummable (allModes d))(a b h:ℝ)
    (A:a∈UnitOpen)(B:b∈UnitOpen)(BA:b<a):
    (∫r,physicalEndpointIntegrand d W R h a r ∂endpointMeasure (rho b))=
      ∫r,endpointReference d a r*lcRealSeed h (1-r) ∂endpointMeasure (rho b):=by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have P:r∈UnitOpen:=⟨hr.1,(hr.2.trans_le (radial_le_source B)).trans B.2⟩
  have C:rho b<a:=(radial_le_source B).trans_lt BA
  unfold physicalEndpointIntegrand endpointKernel endpointReference
  rw [actual_BRRCrossed_long_dDisc d W R S a r A P (hr.2.trans C),Complex.ofReal_re]
  ring

theorem actual_BRRCrossed_collinear_endpoint_inverse
    {ι κ:Type*}[Countable ι][Countable κ](d:ι→PrimaryDatum)(e:κ→PrimaryDatum)
    (W:ShiftedLong d)(V:ShiftedLong e)(R:∀i,DOBlockRead (d i))(T:∀j,DOBlockRead (e j))
    (S:InteriorSummable (allModes d))(U:InteriorSummable (allModes e))
    (a b:ℝ)(A:a∈UnitOpen)(B:b∈UnitOpen)(BA:b<a)
    (H:∀n:ℕ,brRComplexInversion d W R a b ((n:ℂ)+1)=brRComplexInversion e V T a b ((n:ℂ)+1)):
    ∀ᵐ r ∂endpointMeasure (rho b),(brRPacket d W R).dDisc 4 a r=(brRPacket e V T).dDisc 4 a r:=by
  have Q:=actual_BRRCrossed_endpoint_reference d W R S a b A B BA
  have K:=actual_BRRCrossed_endpoint_reference e V T U a b A B BA
  have M:∀n:ℕ,(∫r,endpointReference d a r*lcRealSeed ((n:ℝ)+1) (1-r) ∂endpointMeasure (rho b))=
    ∫r,endpointReference e a r*lcRealSeed ((n:ℝ)+1) (1-r) ∂endpointMeasure (rho b):=by
    intro n
    have J:=H n
    have P:0<(n:ℝ)+1:=by positivity
    have E:(((n:ℝ)+1:ℝ):ℂ)=(n:ℂ)+1:=by push_cast; rfl
    rw [←E,actual_complex_BRRCrossed_real_branch d W R S a b _ A B BA P,
      actual_complex_BRRCrossed_real_branch e V T U a b _ A B BA P] at J
    have F:=Complex.ofReal_injective J
    simpa only [actual_physical_collinear_moment_read d W R S a b _ A B BA,
      actual_physical_collinear_moment_read e V T U a b _ A B BA] using F
  have E:=actual_collinear_reference_injective Q K M
  filter_upwards [ae_restrict_mem measurableSet_Ioo,E] with r hr D
  have P:r∈UnitOpen:=⟨hr.1,(hr.2.trans_le (radial_le_source B)).trans B.2⟩
  have C:rho b<a:=(radial_le_source B).trans_lt BA
  have F:=congrArg (fun x:ℝ=>(x:ℂ)) D
  rw [actual_reference_read d W R S a r A P (hr.2.trans C),
    actual_reference_read e V T U a r A P (hr.2.trans C)] at F
  have L:((1-r:ℝ):ℂ)^2≠0:=pow_ne_zero _ (by exact_mod_cast (sub_pos.mpr P.2).ne')
  exact (div_left_inj' L).mp F

#print axioms actual_BRRCrossed_collinear_endpoint_inverse
end AdS5CFT4.SUSY.CollinearCauchy
