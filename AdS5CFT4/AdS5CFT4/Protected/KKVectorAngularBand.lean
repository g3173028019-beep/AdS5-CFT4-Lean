import AdS5CFT4.Protected.KKSpinTwoAngular
import AdS5CFT4.Protected.KKVectorKilling
/-! Genuine transverse vector band on the round sphere. The axial
one-form f(θ)Y(χ,ψ)dφ is independent of φ and therefore transverse.
The codifferential d has the θ weight w/sin²θ and the spectator
round S³ eigenvalue supplied by the independently checked scalar
angular harmonic. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.RVector
open Real Filter Angular
open scoped Topology
def band(ℓ θ:ℝ):ℝ:=sin θ^2*cos θ^ℓ
def bandPrime(ℓ θ:ℝ):ℝ:=2*sin θ*cos θ*cos θ^ℓ-ℓ*sin θ^3*cos θ^(ℓ-1)
lemma band_deriv(ℓ θ:ℝ)(hc:0<cos θ):HasDerivAt (band ℓ) (bandPrime ℓ θ) θ:=by
 unfold band
 convert ((hasDerivAt_sin θ).pow 2).mul (pcos ℓ hc) using 1 <;> try simp [bandPrime,Pi.pow_apply] <;>ring
lemma band_density(ℓ θ:ℝ)(hs:0<sin θ)(hc:0<cos θ):
 angularVolume θ/sin θ^2*deriv (band ℓ) θ=2*cos θ^(ℓ+4)-ℓ*sin θ^2*cos θ^(ℓ+2):=by
 rw [(band_deriv ℓ θ hc).deriv,bandPrime,angularVolume]
 have c4:cos θ^3*cos θ*cos θ^ℓ=cos θ^(ℓ+4):=by
  rw [show cos θ^3*cos θ=cos θ^4 by ring,←rpow_natCast,←rpow_add hc];congr 1;push_cast;ring
 have c2:cos θ^3*cos θ^(ℓ-1)=cos θ^(ℓ+2):=by
  rw [←rpow_natCast,←rpow_add hc];congr 1;push_cast;ring
 field_simp [hs.ne']
 calc _=2*(cos θ^3*cos θ*cos θ^ℓ)-ℓ*sin θ^2*(cos θ^3*cos θ^(ℓ-1)):=by ring
      _=_:=by rw [c4,c2];ring
lemma band_density_deriv(ℓ θ:ℝ)(hs:0<sin θ)(hc:0<cos θ):
 deriv (fun t=>angularVolume t/sin t^2*deriv (band ℓ) t) θ=
 -4*(ℓ+2)*sin θ*cos θ^(ℓ+3)+ℓ*(ℓ+2)*sin θ^3*cos θ^(ℓ+1):=by
 have s:∀ᶠ t in 𝓝 θ,0<sin t:=continuous_sin.continuousAt.eventually (lt_mem_nhds hs)
 have c:∀ᶠ t in 𝓝 θ,0<cos t:=continuous_cos.continuousAt.eventually (lt_mem_nhds hc)
 have e:(fun t=>angularVolume t/sin t^2*deriv (band ℓ) t)=ᶠ[𝓝 θ] (fun t=>2*cos t^(ℓ+4)-ℓ*sin t^2*cos t^(ℓ+2)):=by
  filter_upwards [s,c] with t ht hu using band_density ℓ t ht hu
 have D:=((pcos (ℓ+4) hc).const_mul 2).sub ((((hasDerivAt_sin θ).pow 2).mul (pcos (ℓ+2) hc)).const_mul ℓ)
 rw [e.deriv_eq]
 have H:HasDerivAt (fun t=>2*cos t^(ℓ+4)-ℓ*sin t^2*cos t^(ℓ+2))
  (-4*(ℓ+2)*sin θ*cos θ^(ℓ+3)+ℓ*(ℓ+2)*sin θ^3*cos θ^(ℓ+1)) θ:=by
  convert D using 1
  · funext t;simp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply];ring
  · simp only [Pi.pow_apply];rw [show ℓ+4-1=ℓ+3 by ring,show ℓ+2-1=ℓ+1 by ring]
    have h:cos θ*cos θ^(ℓ+2)=cos θ^(ℓ+3):=by rw [mul_comm,←rpow_add_one hc.ne'];congr 1;ring
    linear_combination (norm:=ring_nf) 2*ℓ*sin θ*h

 exact H.deriv
/-- θ part plus the spectator S³ Hodge contribution. The latter
does not give a mass by itself; it comes from the same metric. -/
def bandHodge(ℓ θ:ℝ):ℝ:=
 axisHodge (band ℓ) θ+ℓ*(ℓ+2)/(cos θ)^2*band ℓ θ
theorem transverse_band(ℓ θ:ℝ)(hs:0<sin θ)(hc:0<cos θ):
 bandHodge ℓ θ=(ℓ+2)*(ℓ+4)*band ℓ θ:=by
 rw [bandHodge,axisHodge,band_density_deriv ℓ θ hs hc,angularVolume,band]
 have c3:cos θ^(ℓ+3)=cos θ^ℓ*cos θ^3:=by rw [rpow_add hc] <;> norm_num
 have c1:cos θ^(ℓ+1)=cos θ^ℓ*cos θ:=(rpow_add_one hc.ne' ℓ)
 rw [c3,c1]
 have e:(-sin θ^2/(sin θ*cos θ^3))*
   (-4*(ℓ+2)*sin θ*(cos θ^ℓ*cos θ^3)+ℓ*(ℓ+2)*sin θ^3*(cos θ^ℓ*cos θ))=
   4*(ℓ+2)*sin θ^2*cos θ^ℓ-ℓ*(ℓ+2)*sin θ^4*cos θ^ℓ/cos θ^2:=by
   field_simp [hs.ne',hc.ne'] <;>ring
 rw [e]
 rw [show sin θ^4=sin θ^2*(1-cos θ^2) by nlinarith only [congrArg (fun t:ℝ=>t*sin θ^2) (sin_sq_add_cos_sq θ)]]
 field_simp [hc.ne'] <;>ring
theorem spectator_wave(ℓ χ ψ:ℝ)(hs:0<sin χ)(hc:0<cos χ):
 actualSphereLap 1 ℓ χ ψ= -ℓ*(ℓ+2)*radialMode ℓ χ*phaseMode ℓ ψ:=by
 rw [actual_laplacian 1 ℓ χ ψ hs hc];ring
end AdS5CFT4.Protected.KK.RVector
#print axioms AdS5CFT4.Protected.KK.RVector.transverse_band
#print axioms AdS5CFT4.Protected.KK.RVector.spectator_wave
