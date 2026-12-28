import AdS5CFT4.Moduli.D3VolumeTauBlackAction
/-! Literal scalar Euler--Lagrange rows of the selected static
Einstein-frame action, including the canonical nonlinear axion
source. Derivatives of the original momentum functions are taken
on actual real radial fields in the regular exterior f>0. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real Filter Set
open scoped Topology
def Jvolume (A f Up:ℝ→ℝ)(r:ℝ):ℝ:=staticWeight (A r) (f r)*Up r
def Jdilaton (A f P:ℝ→ℝ)(r:ℝ):ℝ:=staticWeight (A r) (f r)*P r
def Jaxion (A f φ Q:ℝ→ℝ)(r:ℝ):ℝ:=staticWeight (A r) (f r)*exp (2*φ r)*Q r
def momentumU (L:ℝ)(A f U Up φ P Q:ℝ→ℝ)(r:ℝ):ℝ:=
    deriv (fun z=>staticScalarDensity L (A r) (f r) (U r) z (φ r) (P r) (Q r)) (Up r)
def momentumPhi (L:ℝ)(A f U Up φ P Q:ℝ→ℝ)(r:ℝ):ℝ:=
    deriv (fun z=>staticScalarDensity L (A r) (f r) (U r) (Up r) (φ r) z (Q r)) (P r)
def momentumChi (L:ℝ)(A f U Up φ P Q:ℝ→ℝ)(r:ℝ):ℝ:=
    deriv (fun z=>staticScalarDensity L (A r) (f r) (U r) (Up r) (φ r) (P r) z) (Q r)
def forceU (L:ℝ)(A f U Up φ P Q:ℝ→ℝ)(r:ℝ):ℝ:=
    deriv (fun z=>staticScalarDensity L (A r) (f r) z (Up r) (φ r) (P r) (Q r)) (U r)
def forcePhi (L:ℝ)(A f U Up φ P Q:ℝ→ℝ)(r:ℝ):ℝ:=
    deriv (fun z=>staticScalarDensity L (A r) (f r) (U r) (Up r) z (P r) (Q r)) (φ r)
def staticELRows (L:ℝ)(A f U Up φ P Q:ℝ→ℝ)(t:ℝ):Prop:=
    HasDerivAt (momentumU L A f U Up φ P Q) (forceU L A f U Up φ P Q t) t∧
    HasDerivAt (momentumPhi L A f U Up φ P Q) (forcePhi L A f U Up φ P Q t) t∧
    HasDerivAt (momentumChi L A f U Up φ P Q) 0 t
def staticScalarCurrents (L:ℝ)(A f U Up φ P Q:ℝ→ℝ)(t:ℝ):Prop:=
    HasDerivAt (Jvolume A f Up) (exp (4*A t)*scalarForce L (U t)) t∧
    HasDerivAt (Jdilaton A f P) (staticWeight (A t) (f t)*exp (2*φ t)*(Q t)^2) t∧
    HasDerivAt (Jaxion A f φ Q) 0 t
theorem constant_momentum_iff {c v t:ℝ}{m j:ℝ→ℝ}(c0:c≠0)
    (eq:m=ᶠ[𝓝 t] fun x=>c*j x):
    HasDerivAt m (c*v) t↔HasDerivAt j v t:=by
  constructor
  · intro h
    have H:HasDerivAt (fun x=>c*j x) (c*v) t:=h.congr_of_eventuallyEq eq.symm
    have J:=H.const_mul c⁻¹
    simpa [←mul_assoc,c0] using J
  · intro h
    exact (h.const_mul c).congr_of_eventuallyEq eq
theorem actual_static_EL_iff {L h t:ℝ}(ht:h<t){A f U Up φ P Q:ℝ→ℝ}
    (fp:∀s>h,0<f s):
    staticELRows L A f U Up φ P Q t↔staticScalarCurrents L A f U Up φ P Q t:=by
  have mU:momentumU L A f U Up φ P Q=ᶠ[𝓝 t] fun z=>(-(80/3):ℝ)*Jvolume A f Up z:=by
    filter_upwards [lt_mem_nhds ht] with z hz
    unfold momentumU Jvolume
    rw [(actual_u_partial L (A z) (U z) (Up z) (φ z) (P z) (Q z) (fp z hz).ne').deriv]
    ring
  have mφ:momentumPhi L A f U Up φ P Q=ᶠ[𝓝 t] fun z=>(-1:ℝ)*Jdilaton A f P z:=by
    filter_upwards [lt_mem_nhds ht] with z hz
    unfold momentumPhi Jdilaton
    rw [(actual_p_partial L (A z) (U z) (Up z) (φ z) (P z) (Q z) (fp z hz).ne').deriv]
    ring
  have mχ:momentumChi L A f U Up φ P Q=ᶠ[𝓝 t] fun z=>(-1:ℝ)*Jaxion A f φ Q z:=by
    filter_upwards [lt_mem_nhds ht] with z hz
    unfold momentumChi Jaxion
    rw [(actual_q_partial L (A z) (U z) (Up z) (φ z) (P z) (Q z) (fp z hz).ne').deriv]
    ring
  have fU:forceU L A f U Up φ P Q t=(-(80/3):ℝ)*(exp (4*A t)*scalarForce L (U t)):=by
    unfold forceU
    rw [(actual_U_partial L (A t) (U t) (Up t) (φ t) (P t) (Q t) (fp t ht).ne').deriv]
    ring
  have fφ:forcePhi L A f U Up φ P Q t=(-1:ℝ)*(staticWeight (A t) (f t)*exp (2*φ t)*(Q t)^2):=by
    unfold forcePhi
    rw [(actual_phi_partial L (A t) (U t) (Up t) (φ t) (P t) (Q t) (fp t ht).ne').deriv]
    ring
  unfold staticELRows staticScalarCurrents
  rw [fU,fφ,constant_momentum_iff (by norm_num:-(80/3:ℝ)≠0) mU,
    constant_momentum_iff (by norm_num:(-1:ℝ)≠0) mφ,
    show (0:ℝ)=(-1:ℝ)*(0:ℝ) by ring,
    constant_momentum_iff (by norm_num:(-1:ℝ)≠0) mχ]
  simp
#print axioms actual_static_EL_iff
end AdS5CFT4.Moduli.VolumeWarp
