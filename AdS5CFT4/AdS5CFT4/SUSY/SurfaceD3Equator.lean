import AdS5CFT4.SUSY.SurfaceSUSYCount
import AdS5CFT4.SUSY.SchurGiantPlaneRotation
/-! The precise sphere circle in the actual ambient spin bundle
used for the surface defect. Choose the mutually orthogonal
real axes 4,5 so their intrinsic pair at the north reference
point is exactly τ₃τ₄, the same internal Clifford pair used in
the independent field-theory projection. The whole equator
lies in the checked non-antipodal Killing-spinor chart. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
open SphereSpin

def equatorN(φ:ℝ):SV:=scalarPos (cos φ) (sin φ) (axis 4) (axis 5)
def equatorP(φ:ℝ):SV:=thetaVec (cos φ) (sin φ) (axis 4) (axis 5)
lemma a4_unit:SphereSpin.inner (axis 4) (axis 4)=1:=by rw [inner_axis_left];simp [axis]
lemma a5_unit:SphereSpin.inner (axis 5) (axis 5)=1:=by rw [inner_axis_left];simp [axis]
lemma a45_orth:SphereSpin.inner (axis 4) (axis 5)=0:=by rw [inner_axis_left];norm_num [axis]
lemma equatorN_unit(φ:ℝ):SphereSpin.inner (equatorN φ) (equatorN φ)=1:=
 position_unit _ _ _ _ (by rw [add_comm];exact Real.sin_sq_add_cos_sq φ) a4_unit a5_unit a45_orth
lemma equatorP_unit(φ:ℝ):SphereSpin.inner (equatorP φ) (equatorP φ)=1:=
 theta_unit _ _ _ _ (by rw [add_comm];exact Real.sin_sq_add_cos_sq φ) a4_unit a5_unit a45_orth
lemma equator_orth(φ:ℝ):SphereSpin.inner (equatorN φ) (equatorP φ)=0:=
 theta_tangent _ _ _ _ a4_unit a5_unit a45_orth
lemma equator_chart(φ:ℝ):1+equatorN φ 0≠0:=by
 simp [equatorN,scalarPos,axis]
lemma pair_tau45:pairSlash (axis 4) (axis 5)=τ 3*τ 4:=by
 have E:=gamma_pair nvec (axis 4) (axis 5) (by rw [show nvec=axis 0 by rfl];exact axis0_unit)
    (by rw [show nvec=axis 0 by rfl,inner_axis_left];norm_num [axis])
    (by rw [show nvec=axis 0 by rfl,inner_axis_left];norm_num [axis])
 rw [←E]
 change upper (τ8 3)*upper (τ8 4)=_
 rw [upper_tau8,upper_tau8]
theorem equator_gamma(φ:ℝ):τdir (equatorN φ) (equatorP φ)=Complex.I • (τ 3*τ 4):=by
 unfold τdir equatorN equatorP
 rw [unit_normal_theta_cliff _ _ _ _ (by rw [add_comm];exact Real.sin_sq_add_cos_sq φ) a4_unit a5_unit a45_orth,
     upper_smul,←pairSlash,pair_tau45]
theorem equator_gamma_unit(φ:ℝ):
 τdir (equatorN φ) (equatorP φ)*τdir (equatorN φ) (equatorP φ)=1:=
 τdir_square _ _ (equatorN_unit φ) (equator_orth φ) (equatorP_unit φ)
theorem equator_winding_jet(φ0 ψ:ℝ)(i:Fin 6):
 HasDerivAt (fun t=>equatorN (φ0-t) i) (-(equatorP (φ0-ψ) i)) ψ:=by
 unfold equatorN equatorP scalarPos thetaVec
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 have H:HasDerivAt (fun t:ℝ=>φ0-t) (-1) ψ:=by simpa using (hasDerivAt_id' ψ).const_sub φ0
 have C:=H.cos.ofReal_comp
 have S:=H.sin.ofReal_comp
 convert (C.mul_const (axis 4 i)).add (S.mul_const (axis 5 i)) using 1
 simp;ring
#print axioms equator_chart
#print axioms equator_gamma
#print axioms equator_winding_jet
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
