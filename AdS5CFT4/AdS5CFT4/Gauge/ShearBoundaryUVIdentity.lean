import AdS5CFT4.Gauge.ShearComplexUVHolomorphic
import AdS5CFT4.Gauge.ShearComplexUVTransfer
import AdS5CFT4.Gauge.ShearRealScattering
/-! At q=−iω the actual complex UV polynomial, remainder data
and canonical pair are literally the same as the independently
constructed real-frequency UV system. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (S extn)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open AdS5CFT4.Gauge.Chaos.Euler
theorem boundary_q2 (ω:ℝ):(-I*(ω:ℂ))^2= -(ω:ℂ)^2:=by
  calc (-I*(ω:ℂ))^2=I^2*(ω:ℂ)^2:=by ring
    _=_:=by rw [I_sq];ring
theorem boundary_alpha (ω:ℝ):alphaC (-I*(ω:ℂ))=(alpha ω:ℂ):=by
  unfold alphaC alpha;rw [boundary_q2];push_cast;ring
theorem boundary_beta (ω:ℝ):betaC (-I*(ω:ℂ))=(beta ω:ℂ):=by
  unfold betaC beta
  rw [show (-I*(ω:ℂ))^4=((-I*(ω:ℂ))^2)^2 by ring,boundary_q2]
  push_cast;ring
theorem boundary_source_poly (ω s:ℝ):sourceC (-I*(ω:ℂ)) s=(source ω s:ℂ):=by
  unfold sourceC source;rw [boundary_alpha,boundary_beta];push_cast;ring
theorem boundary_source_polyD_poly (ω s:ℝ):sourceCD (-I*(ω:ℂ)) s=(sourceD ω s:ℂ):=by
  unfold sourceCD sourceD;rw [boundary_alpha,boundary_beta];push_cast;ring
theorem boundary_coef (ω:ℝ) (B:Band) (t:Seg):uvCoefCC (-I*(ω:ℂ)) B t=(uvCoefC ω B t:ℂ):=by
  unfold uvCoefCC uvCoefC regMassC regMass massC mass
  rw [boundary_q2]
  push_cast;ring
theorem boundary_tip (ω:ℝ) (B:Band) (t:Seg):uvHC (-I*(ω:ℂ)) B t=(uvH ω B t:ℂ):=by
  unfold uvHC uvH;dsimp only
  rw [boundary_q2,boundary_alpha,boundary_beta,boundary_source_poly];push_cast;ring
theorem boundary_uvData (ω:ℝ) (B:Band) (src vev:ℂ):uvDataC (-I*(ω:ℂ)) B src vev=uvData ω B src vev:=by
  have C:complexMap (uvCoefCC (-I*(ω:ℂ)) B) (uvCoefCC_cont (-I*(ω:ℂ)) B)=realMap (uvCoefC ω B) (uvCoefC_cont ω B):=by
    ext t;exact boundary_coef ω B t
  have H:complexMap (uvHC (-I*(ω:ℂ)) B) (uvHC_cont (-I*(ω:ℂ)) B)=realMap (uvH ω B) (uvH_cont ω B):=by
    ext t;exact boundary_tip ω B t
  unfold uvDataC uvData;rw [C,H]
theorem boundary_uvPair (ω:ℝ) (B:Band) (src:ℂ) (V:X) (u:ℝ):uvPairC (-I*(ω:ℂ)) B src V u=uvPair ω B src V u:=by
  unfold uvPairC uvPair uTensorC uTensor uCanonC uCanon uSlopeC uSlope
  rw [boundary_source_poly,boundary_source_polyD_poly]

#print axioms boundary_uvData
#print axioms boundary_uvPair
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

