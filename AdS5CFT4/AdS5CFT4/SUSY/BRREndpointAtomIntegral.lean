import AdS5CFT4.SUSY.BRREndpointAtomBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Genuine L¹ endpoint inversion atom with a uniform integrated bound
by the original interior primary block at the reference radius b.
The logarithmic mass and physical sine phase are both actual; no
lower bound p≥p₀>0 is used. -/
noncomputable section
namespace AdS5CFT4.SUSY.CrossedDO
open Real Set Filter MeasureTheory MarginalSpin PositiveLightcone PositiveCrossing
open scoped Topology

abbrev endpointMeasure(c:ℝ):Measure ℝ:=volume.restrict (Ioo (0:ℝ) c)

lemma actual_primaryBlock_measurable(d:PrimaryDatum)(a:ℝ):Measurable (fun r=>primaryBlock d r a):=by
  unfold primaryBlock lcSum
  apply Measurable.tsum
  intro i
  unfold lcCell
  have Q:Measurable rho:=radial_cont.measurable
  fun_prop

lemma actual_lcRealSeed_measurable(h:ℝ):Measurable (lcRealSeed h):=by
  have Q:Measurable (gaussRealSeries h 0):=by
    unfold gaussRealSeries
    apply Measurable.tsum
    intro n
    fun_prop
  unfold lcRealSeed
  fun_prop

lemma actual_endpoint_atom_measurable(d:PrimaryDatum)(h a:ℝ):Measurable (endpointAtom d h a):=by
  have Q:=actual_primaryBlock_measurable d a
  have K:=actual_lcRealSeed_measurable h
  unfold endpointAtom endpointKernel brRFactor
  fun_prop

lemma actual_endpoint_const_nonneg(h a c:ℝ)(H:0<h)(A:a∈UnitOpen)(C:c∈UnitOpen):0≤endpointConst h a c:=by
  unfold endpointConst
  have U:0<1-c:=sub_pos.mpr C.2
  exact div_nonneg (div_nonneg (mul_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr A.2.le) A.1.le) _)
      (realGaussBound_pos H).le) (pow_nonneg U.le _)) (pow_nonneg C.1.le _)

theorem actual_endpoint_atom_integral(d:PrimaryDatum)(S:InteriorSummable (primaryMode d))
    (h a b:ℝ)(H:0<h)(A:a∈UnitOpen)(B:b∈UnitOpen)(W:(d.spin:ℝ)+6<d.dim):
    Integrable (endpointAtom d h a) (endpointMeasure (rho b)) ∧
      (∫r,‖endpointAtom d h a r‖ ∂endpointMeasure (rho b))≤
        endpointConst h a (rho b)*endpointMassBound (rho b)*primaryBlock d b a:=by
  let c:=rho b
  let p:=endpointExponent d
  have C:c∈UnitOpen:=⟨radial_pos B.1 B.2,(radial_le_source B).trans_lt B.2⟩
  have P:0<p:=actual_endpoint_exponent_pos d W
  have Q:0≤endpointConst h a c*primaryBlock d b a:=
    mul_nonneg (actual_endpoint_const_nonneg h a c H A C) (primaryBlock_nonneg d b a B A)
  let K:=endpointConst h a c*primaryBlock d b a*endpointPhase p
  have I:Integrable (endpointLogWeight p c) (endpointMeasure c):=actual_endpoint_log_integrable p c P C.1
  have J:Integrable (fun r=>K*endpointLogWeight p c r) (endpointMeasure c):=I.const_mul K
  have E:∀ᵐ r ∂endpointMeasure c,‖endpointAtom d h a r‖≤K*endpointLogWeight p c r:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have X:r∈UnitOpen:=⟨hr.1,hr.2.trans C.2⟩
    rw [Real.norm_of_nonneg (actual_endpoint_atom_nonneg d h a r H A X)]
    have L:=actual_endpoint_atom_bound d S h a b r H A B hr W
    dsimp only [K]
    linarith only [L]
  have Z:Integrable (endpointAtom d h a) (endpointMeasure c):=
    J.mono' (actual_endpoint_atom_measurable d h a).aestronglyMeasurable E
  refine ⟨Z,?_⟩
  have L:=integral_mono_ae Z.norm J E
  rw [integral_const_mul] at L
  change _≤K*(∫r in Ioo (0:ℝ) c,endpointLogWeight p c r) at L
  rw [actual_endpoint_log_mass p c P C.1] at L
  have U:=actual_endpoint_phase_uniform p c P C
  calc
    _≤K*(1/p^2-Real.log c/p):=L
    _=endpointConst h a c*primaryBlock d b a*(endpointPhase p*(1/p^2-Real.log c/p)):=by dsimp [K];ring
    _≤endpointConst h a c*primaryBlock d b a*endpointMassBound c:=mul_le_mul_of_nonneg_left U Q
    _=_:=by ring

#print axioms actual_primaryBlock_measurable
#print axioms actual_endpoint_atom_integral
end AdS5CFT4.SUSY.CrossedDO
