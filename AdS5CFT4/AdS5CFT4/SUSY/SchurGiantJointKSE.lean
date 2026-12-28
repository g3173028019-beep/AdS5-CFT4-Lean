import AdS5CFT4.SUSY.SchurDualGiantRadialFrame
import AdS5CFT4.SUSY.SchurDualGiantRadialKappa
import AdS5CFT4.SUSY.SchurGiantHalfSeeds
/-! Independent physical radial coframe/κ/initial family integration.
The selected two actual D3 probes share the identical 16-real
Killing seed condition. Scope: regular classical trajectories and
oriented tangent frames; not full quantization of giant gravitons. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
theorem dual_radial_phys{L:ℝ}(hL:0<L)(α:ℝ)(v:V16):
 (1/L:ℝ) • deriv (fun t=>radialSpin t v) α=
 (1/(2*L):ℝ) • (aK (gLower rid) *ᵥ radialSpin α v):=by
 rw [(radialSpinKSE α v).deriv,lower_radial,dualRadial,smul_smul]
 congr 1
 field_simp [hL.ne']
theorem actual_dual_giant_half{L α:ℝ}(hL:0<L)(hα:0<α)(t:ℝ)(v:V16):
 ((dualD3Kappa L (cosh α) (sinh α) (τdir (planeN (t/L)) (planeP (t/L)))).submatrix Sum.inl Sum.inl) *ᵥ
   radialSpin α (centerSpin L t v)=radialSpin α (centerSpin L t v)↔
 ∃u:GiantHalfData,v=giantHalfSeed u:=by
 rw [dual_gate_actual hL (Real.sinh_pos_iff.mpr hα) (Real.cosh_sq_sub_sinh_sq α),
     dual_giant_full_time_plane hα,actual_giant_half]
theorem actual_sphere_giant_half{L c s:ℝ}(hL:0<L)(hs:0<s)(h:c^2+s^2=1)
 (t:ℝ)(m:SV)(hm:SphereSpin.inner m m=1)
 (h0:SphereSpin.inner (SphereSpin.axis 0) m=0)(h1:SphereSpin.inner (SphereSpin.axis 1) m=0)
 (U V W:M)
 (hVol:τdir (scalarPos c s (planeN (t/L)) m) (thetaVec c s (planeN (t/L)) m)*
       τdir (scalarPos c s (planeN (t/L)) m) (planeP (t/L))*U*V*W=1)
 (v:V16):
 ((giantKappa L c s (τdir (scalarPos c s (planeN (t/L)) m) (planeP (t/L))) U V W).submatrix Sum.inl Sum.inl) *ᵥ
 centerSpin L t v=centerSpin L t v↔∃u:GiantHalfData,v=giantHalfSeed u:=by
 let P:=giantPlaneAt (t/L) m hm h0 h1
 change ((giantKappa L c s (τdir (scalarPos c s P.n P.m) P.p) U V W).submatrix Sum.inl Sum.inl) *ᵥ
 centerSpin L t v=centerSpin L t v↔_
 rw [giant_gate_read P hL hs h U V W hVol]
 exact (genuine_giant_time_seed L t m hm h0 h1 c s v).trans (actual_giant_half v)
#print axioms dual_radial_phys
#print axioms actual_dual_giant_half
#print axioms actual_sphere_giant_half
end AdS5CFT4.SUSY.IIBSpin
