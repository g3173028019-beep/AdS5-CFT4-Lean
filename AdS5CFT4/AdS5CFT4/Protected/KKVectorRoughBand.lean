import AdS5CFT4.Protected.KKVectorAngularBand
/-! Reconstructed rough angular Laplacian of the covector f(θ)Y dφ,
in the same metric. In addition to ∇θ Aφ=f′−cotθ f there is the
nonzero ∇φ Aθ=−cotθ f. Both appear in the second covariant derivative;
omitting the latter would change the mass. The spectator S³ trace
contributes −3 tanθ∇θ Aφ plus its scalar angular Laplacian. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.RVector
open Real Filter
open scoped Topology
def cotθ(θ:ℝ):ℝ:=cos θ/sin θ
def tanθ(θ:ℝ):ℝ:=sin θ/cos θ
def roughSlot(θ f f1 f2 la:ℝ):ℝ:=
 -- θ slot, two covector Christoffels
 f2-2*cotθ θ*f1+(cotθ θ^2+1/(sin θ)^2)*f+
 -- φ slot includes ∇φ Aθ
 cotθ θ*f1-2*cotθ θ^2*f+
 -- all three spectator directions
 (-3*tanθ θ*(f1-cotθ θ*f)-la/(cos θ)^2*f)
lemma covariant_trace {θ:ℝ}(hs:sin θ≠0)(hc:cos θ≠0)(f f1 f2 la:ℝ):
 roughSlot θ f f1 f2 la=f2-(cotθ θ+3*tanθ θ)*f1+4*f-la/(cos θ)^2*f:=by
 unfold roughSlot cotθ tanθ
 field_simp [hs,hc]
 linear_combination (norm:=ring_nf) -cos θ^2*f*(sin_sq_add_cos_sq θ)
lemma axis_read {θ:ℝ}(hs:0<sin θ)(hc:0<cos θ)(f:ℝ→ℝ)(f2:ℝ)
 (h:HasDerivAt (deriv f) f2 θ):
 axisHodge f θ= -f2+(cotθ θ+3*tanθ θ)*deriv f θ:=by
 have e:(fun t=>angularVolume t/sin t^2*deriv f t)=ᶠ[𝓝 θ] (fun t=>cos t^3/sin t*deriv f t):=by
  have s:∀ᶠ t in 𝓝 θ,sin t≠0:=continuous_sin.continuousAt.eventually_ne hs.ne'
  filter_upwards [s] with t ht;unfold angularVolume;field_simp [ht] <;>ring
 have d:HasDerivAt (fun t:ℝ=>cos t^3/sin t) (-3*cos θ^2-cos θ^4/sin θ^2) θ:=by
  convert ((hasDerivAt_cos θ).pow 3).div (hasDerivAt_sin θ) hs.ne' using 1
  simp only [Pi.pow_apply];field_simp [hs.ne'];ring
 unfold axisHodge cotθ tanθ;rw [e.deriv_eq]
 have q:=d.mul h
 change HasDerivAt (fun t=>cos t^3/sin t*deriv f t) _ θ at q
 rw [q.deriv];unfold angularVolume
 field_simp [hs.ne',hc.ne'];ring
/-- With actual regular derivatives of the same selected f, the
covariant rough trace has eigenvalue 4−(ℓ+2)(ℓ+4). -/
theorem rough_family (ℓ θ:ℝ)(hs:0<sin θ)(hc:0<cos θ)(f2:ℝ)
 (h:HasDerivAt (deriv (band ℓ)) f2 θ):
 roughSlot θ (band ℓ θ) (deriv (band ℓ) θ) f2 (ℓ*(ℓ+2))=
 (4-(ℓ+2)*(ℓ+4))*band ℓ θ:=by
 rw [covariant_trace hs.ne' hc.ne']
 have H:=transverse_band ℓ θ hs hc
 rw [bandHodge,axis_read hs hc _ _ h] at H
 linear_combination -H
theorem actual_rough (ℓ θ:ℝ)(hs:0<sin θ)(hc:0<cos θ):
 roughSlot θ (band ℓ θ) (deriv (band ℓ) θ) (deriv (deriv (band ℓ)) θ) (ℓ*(ℓ+2))=
 (4-(ℓ+2)*(ℓ+4))*band ℓ θ:=by
 have e:deriv (band ℓ)=ᶠ[𝓝 θ] bandPrime ℓ:=by
  have c:∀ᶠ t in 𝓝 θ,0<cos t:=continuous_cos.continuousAt.eventually (lt_mem_nhds hc)
  filter_upwards [c] with t ht using (band_deriv ℓ t ht).deriv
 have D:DifferentiableAt ℝ (bandPrime ℓ) θ:=by
  unfold bandPrime;fun_prop (disch:=exact hc.ne')
 have H:=D.hasDerivAt.congr_of_eventuallyEq e
 rw [e.deriv_eq];exact rough_family ℓ θ hs hc _ H
end AdS5CFT4.Protected.KK.RVector
#print axioms AdS5CFT4.Protected.KK.RVector.rough_family

#print axioms AdS5CFT4.Protected.KK.RVector.actual_rough
