import AdS5CFT4.Moduli.D3VolumeTauBlackEL
/-! The original ten-dimensional static radial axion/dilaton
divergence equations in the simultaneous breathing geometry.
Compute the true exterior inverse metric and warped volume density:
sqrt|g10| g10^rr = L⁵ e^(4A) f (the independent angular density
factors out). This proves the two actual IIB scalar rows in
the black exterior, not merely the canonical effective equations.
-/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real Matrix Filter
open scoped Topology
def external10 (A U f:ℝ):AdS5CFT4.Moduli.Metric5:=exp (-10*U/3) • blackMetric A f
def externalInv10 (A U f:ℝ):AdS5CFT4.Moduli.Metric5:=exp (10*U/3) • blackInverse A f
theorem actual_external10_inverse (A U:ℝ){f:ℝ}(f0:f≠0):
    external10 A U f*externalInv10 A U f=1:=by
  unfold external10 externalInv10
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,actual_black_inverse A f0,
    ←exp_add,show -10*U/3+10*U/3=0 by ring,exp_zero,one_smul]
theorem actual_external_radial_inv (A U f:ℝ):
    externalInv10 A U f 4 4=exp (10*U/3)*f:=by
  simp [externalInv10,blackInverse,Matrix.smul_apply,diagonal_apply,smul_eq_mul]
def blackDensity10 (L A U f:ℝ):ℝ:=warpedProductDensity L U (blackMetric A f)
theorem actual_black_density10 {L:ℝ}(lp:0<L)(A U:ℝ){f:ℝ}(f0:f≠0):
    blackDensity10 L A U f=L^5*exp (-10*U/3)*exp (4*A):=by
  unfold blackDensity10
  rw [actual_volume_density lp,actual_black_density A f0]
theorem actual_black_current_factor {L:ℝ}(lp:0<L)(A U:ℝ){f:ℝ}(f0:f≠0):
    blackDensity10 L A U f*externalInv10 A U f 4 4=L^5*staticWeight A f:=by
  rw [actual_black_density10 lp A U f0,actual_external_radial_inv]
  unfold staticWeight
  have h:exp (-10*U/3)*exp (10*U/3)=1:=by rw [←exp_add,show -10*U/3+10*U/3=0 by ring,exp_zero]
  linear_combination (L^5*exp (4*A)*f)*h
def currentPhi10 (L:ℝ)(A f U P:ℝ→ℝ)(r:ℝ):ℝ:=
    blackDensity10 L (A r) (U r) (f r)*externalInv10 (A r) (U r) (f r) 4 4*P r
def currentChi10 (L:ℝ)(A f U φ Q:ℝ→ℝ)(r:ℝ):ℝ:=
    blackDensity10 L (A r) (U r) (f r)*externalInv10 (A r) (U r) (f r) 4 4*exp (2*φ r)*Q r
def sourcePhi10 (L:ℝ)(A f U φ Q:ℝ→ℝ)(r:ℝ):ℝ:=
    blackDensity10 L (A r) (U r) (f r)*exp (2*φ r)*externalInv10 (A r) (U r) (f r) 4 4*(Q r)^2
/-- Original scalar equations multiplied by the actual positive
volume density. Angular integration is independent of radius,
and the axion equation is the divergence of its weighted current. -/
def staticTau10Eq (L:ℝ)(A f U φ P Q:ℝ→ℝ)(r:ℝ):Prop:=
    HasDerivAt (currentPhi10 L A f U P) (sourcePhi10 L A f U φ Q r) r∧
    HasDerivAt (currentChi10 L A f U φ Q) 0 r
theorem actual_static_tau10_iff {L h t:ℝ}(lp:0<L)(ht:h<t)
    {A f U φ P Q:ℝ→ℝ}(fp:∀r>h,0<f r):
    staticTau10Eq L A f U φ P Q t↔
      HasDerivAt (Jdilaton A f P) (staticWeight (A t) (f t)*exp (2*φ t)*(Q t)^2) t∧
      HasDerivAt (Jaxion A f φ Q) 0 t:=by
  have E:currentPhi10 L A f U P=ᶠ[𝓝 t] (fun z=>L^5*Jdilaton A f P z):=by
    filter_upwards [lt_mem_nhds ht] with z hz
    unfold currentPhi10 Jdilaton
    rw [actual_black_current_factor lp (A z) (U z) (fp z hz).ne']
    ring
  have F:currentChi10 L A f U φ Q=ᶠ[𝓝 t] (fun z=>L^5*Jaxion A f φ Q z):=by
    filter_upwards [lt_mem_nhds ht] with z hz
    unfold currentChi10 Jaxion
    rw [actual_black_current_factor lp (A z) (U z) (fp z hz).ne']
    ring
  have S:sourcePhi10 L A f U φ Q t=L^5*(staticWeight (A t) (f t)*exp (2*φ t)*(Q t)^2):=by
    unfold sourcePhi10
    calc _=blackDensity10 L (A t) (U t) (f t)*externalInv10 (A t) (U t) (f t) 4 4*exp (2*φ t)*(Q t)^2:=by ring
      _=_:=by rw [actual_black_current_factor lp (A t) (U t) (fp t ht).ne'];ring
  unfold staticTau10Eq
  rw [S,constant_momentum_iff (pow_ne_zero 5 lp.ne') E,
    show (0:ℝ)=L^5*(0:ℝ) by ring,constant_momentum_iff (pow_ne_zero 5 lp.ne') F]
  simp
#print axioms actual_external10_inverse
#print axioms actual_black_current_factor
#print axioms actual_static_tau10_iff
end AdS5CFT4.Moduli.VolumeWarp
