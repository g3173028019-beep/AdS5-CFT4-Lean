import AdS5CFT4.Moduli.SchwingerFreeFermiGraph
import AdS5CFT4.Moduli.SchwingerDiskAction
/-! Exact moving boundary contribution to the finite-mass
electric NG saddle. The cutoff z=z0 is imposed on the genuine Fermi
coordinates; no fixed-radius approximation of the electric term. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerFree
open Real MeasureTheory
open AdS5CFT4.Moduli.Schwinger (shc shc_zero shc_cont sinh_of_shc)
open scoped Interval Topology

theorem cutoff_condition {rho z0:ℝ}(zp:0<z0)(e u:ℝ)(h:z rho e u=z0):
    cosh u=(rho/z0+sinh e)/cosh e:=by
  unfold z at h
  have A:rho=z0*D e u:=(div_eq_iff (positive_D e u).ne').mp h
  apply (eq_div_iff (cosh_pos e).ne').mpr
  rw [A]
  unfold D
  field_simp [zp.ne'];ring

theorem actual_boundary_radius {rho z0:ℝ}(zp:0<z0)(e u:ℝ)(h:z rho e u=z0):
    r rho e u^2/z0^2=(rho/z0)^2-1+2*(rho/z0)*sinh e:=by
  have A:r rho e u=z0*B e u:=by
    rw [←h]
    unfold r z
    ring
  have Dd:=cutoff_condition zp e u h
  have E:cosh e*cosh u=rho/z0+sinh e:=by
    rw [Dd]
    field_simp [(cosh_pos e).ne']
  rw [A,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ zp.ne')]
  unfold B
  calc
    _=(cosh e*cosh u)^2-cosh e^2:=by
      linear_combination -cosh e^2*cosh_sq_sub_sinh_sq u
    _=_:=by rw [E];linear_combination -(cosh_sq_sub_sinh_sq e)

def polarX(R:ℝ→ℝ)(θ:ℝ):ℝ:=R θ*cos θ
def polarY(R:ℝ→ℝ)(θ:ℝ):ℝ:=R θ*sin θ

theorem actual_electric_polar {R:ℝ→ℝ}{θ v:ℝ}(h:HasDerivAt R v θ):
    polarX R θ*deriv (polarY R) θ-polarY R θ*deriv (polarX R) θ=(R θ)^2:=by
  rw [show deriv (polarX R) θ=_ from (h.mul (hasDerivAt_cos θ)).deriv,
    show deriv (polarY R) θ=_ from (h.mul (hasDerivAt_sin θ)).deriv]
  unfold polarX polarY
  linear_combination (R θ)^2*cos_sq_add_sin_sq θ

theorem actual_baseline(u:ℝ):(∫s in (0:ℝ)..u,sinh s)=cosh u-1:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hasDerivAt_cosh s)
    (continuous_sinh.intervalIntegrable _ _),cosh_zero]

def boundaryAction(C E z0 c e:ℝ):ℝ:=
  C*((c+sinh e)/cosh e-1)-E*z0^2/2*(c^2-1+2*c*sinh e)

theorem actual_boundary_action {rho z0:ℝ}(zp:0<z0)(C E e u:ℝ)(h:z rho e u=z0):
    C*(∫s in (0:ℝ)..u,sinh s)-E/2*(r rho e u)^2=
      boundaryAction C E z0 (rho/z0) e:=by
  rw [actual_baseline,cutoff_condition zp e u h]
  unfold boundaryAction
  have H: (r rho e u)^2=((rho/z0)^2-1+2*(rho/z0)*sinh e)*z0^2:=
    (div_eq_iff (pow_ne_zero _ zp.ne')).mp (actual_boundary_radius zp e u h)
  rw [H]
  ring

def boundaryExcess(C c e F:ℝ):ℝ:=
  -C*(c+sinh (e*F))*F^2*shc (e*F)^2/(cosh (e*F)*(cosh (e*F)+1))

theorem saddle_match {T L z0 E:ℝ}(zp:0<z0)(ep:0<E):
    E*z0^2*SchwingerDisk.starU T L z0 E=T*L^2:=by
  unfold SchwingerDisk.starU SchwingerDisk.critical
  field_simp [zp.ne',ep.ne']

theorem actual_boundary_defect {C E z0 c e:ℝ}(h:E*z0^2*c=C):
    boundaryAction C E z0 c e-boundaryAction C E z0 c 0=
      -C*(c+sinh e)*(sinh e)^2/(cosh e*(cosh e+1)):=by
  unfold boundaryAction
  norm_num
  let k:=cosh e
  have kp:0<k:=cosh_pos _
  have P:sinh e^2=k^2-1:=by dsimp [k];linarith [cosh_sq_sub_sinh_sq e]
  change C*((c+sinh e)/k-1)-E*z0^2/2*(c^2-1+2*c*sinh e)-(C*(c-1)-E*z0^2/2*(c^2-1))= _
  calc
    _=C*((c+sinh e)/k-c)- (E*z0^2*c)*sinh e:=by ring
    _=_:=by rw [h,P];field_simp [kp.ne',show k+1≠0 by positivity];ring

theorem actual_boundary_excess {C E z0 c e:ℝ}(h:E*z0^2*c=C)(he:e≠0)(F:ℝ):
    (boundaryAction C E z0 c (e*F)-boundaryAction C E z0 c 0)/e^2=
      boundaryExcess C c e F:=by
  rw [actual_boundary_defect h,show sinh (e*F)^2=e^2*F^2*shc (e*F)^2 by rw [sinh_of_shc];ring]
  unfold boundaryExcess
  field_simp [he,(cosh_pos (e*F)).ne',show cosh (e*F)+1≠0 by positivity]

theorem exact_boundary_hessian (C c F:ℝ):2*boundaryExcess C c 0 F= -C*c*F^2:=by
  unfold boundaryExcess
  norm_num [shc_zero]
  ring

#print axioms actual_boundary_radius
#print axioms actual_electric_polar
#print axioms actual_boundary_action
#print axioms actual_boundary_excess
#print axioms exact_boundary_hessian
end AdS5CFT4.Moduli.SchwingerFree
