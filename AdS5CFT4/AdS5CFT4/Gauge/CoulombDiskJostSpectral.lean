import AdS5CFT4.Gauge.CoulombDiskJostMaxwell
import AdS5CFT4.Gauge.CoulombDiskJostGamma
import AdS5CFT4.Protected.KKVectorSourceUnit
/-! Absolute absorptive part of the selected continuum branch,
same for the SO(4) and SO(2) preserved current transverse channels.
The classical Lorentzian retarded flux dictionary is an explicit
physical input: -Im G_R = W Im(A* A') / g5² for boundary source one.
Real local UV counterterms do not change this absorptive part.
This establishes neither spectral completeness nor a zero-frequency
delta weight or finite N quantum correction. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real Set Filter
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open AdS5CFT4.Gauge.CoulombDiskCurrent
open scoped Topology ComplexConjugate
def normalizedMode(L a q p z:ℝ):ℂ:=physicalJost L a q p z/sourceAmp L a p
theorem actual_source_norm {L a p:ℝ}(hl:0<L)(ha:0<a)(pp:0<p):
    normSq (sourceAmp L a p)=normSq (uvAmp p)/(4*k L a*L)∧sourceAmp L a p≠0:=by
  have Z:0<4*k L a*L:=by positivity [kpos hl ha]
  constructor
  · unfold sourceAmp
    rw [normSq_div,normSq_ofReal,←pow_two,Real.sq_sqrt Z.le]
  · exact div_ne_zero (actual_amp_nonzero pp) (ofReal_ne_zero.mpr (Real.sqrt_pos.2 Z).ne')
theorem actual_unit_source {L a p:ℝ}(hl:0<L)(ha:0<a)(pp:0<p)(q:ℝ)(hq:q=2∨q= -4):
    Tendsto (normalizedMode L a q p) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have N:sourceAmp L a p≠0:=(actual_source_norm hl ha pp).2
  have H:sourceAmp L a p/sourceAmp L a p=1:=div_self N
  rw [←H]
  exact (actual_UV_source hl ha pp q hq).div_const _
theorem normalized_actual_derivative {L a z p:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q:ℝ):
    HasDerivAt (normalizedMode L a q p) (physicalD L a q p z/sourceAmp L a p) z:=
  (actual_physical_jets hl ha hz q p).1.div_const _
theorem actual_unit_flux {L a z p ω:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(pp:0<p)(q:ℝ)
    (M:ω^2=k L a^2*(1+4*p^2)):
    W L a q z*(conj (normalizedMode L a q p z)*
      (deriv (normalizedMode L a q p) z)).im=
      Real.pi*L*ω^2/2*Real.tanh (Real.pi*p):=by
  have N:sourceAmp L a p≠0:=(actual_source_norm hl ha pp).2
  have P0:0<normSq (sourceAmp L a p):=Complex.normSq_pos.mpr N
  have R:(conj (physicalJost L a q p z/sourceAmp L a p)*
      (physicalD L a q p z/sourceAmp L a p))=
      (conj (physicalJost L a q p z)*physicalD L a q p z)/(normSq (sourceAmp L a p):ℂ):=by
    rw [map_div₀,←mul_div_mul_comm,mul_comm (conj (sourceAmp L a p)),mul_conj]
  rw [(normalized_actual_derivative hl ha hz q).deriv,normalizedMode,R]
  rw [Complex.div_ofReal_im,←mul_div_assoc]
  change physicalFlux L a q p z/normSq (sourceAmp L a p)=_
  rw [actual_physical_constant hl ha hz q p M,(actual_source_norm hl ha pp).1,
      actual_amp_norm pp,M,Real.tanh_eq_sinh_div_cosh]
  have A:0<k L a:=kpos hl ha
  have B:0<Real.sinh (Real.pi*p):=Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos pp)
  field_simp [A.ne',hl.ne',pp.ne',Real.pi_ne_zero,B.ne',(Real.cosh_pos _).ne',show p^2+1/4≠0 by positivity]
  ring
theorem actual_planar_absorptive {gs α L G10 G r a z p ω:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(hap:0<a)(hz:0<z)(pp:0<p)(q:ℝ)(N:ℕ)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G)
    (M:ω^2=k L a^2*(1+4*p^2)):
    Protected.KK.RVector.inverseCoupling L G/L*
      (W L a q z*(conj (normalizedMode L a q p z)*deriv (normalizedMode L a q p) z).im)=
      (N:ℝ)^2*ω^2/(16*Real.pi)*Real.tanh (Real.pi*p):=by
  rw [(Protected.KK.RVector.physical_source hg ha hl ht hG hr N flux iib red).1,
    actual_unit_flux hl hap hz pp q M]
  field_simp [hl.ne',Real.pi_ne_zero];ring
#print axioms actual_unit_source
#print axioms actual_unit_flux
#print axioms actual_planar_absorptive
end AdS5CFT4.Gauge.CoulombDiskJost
