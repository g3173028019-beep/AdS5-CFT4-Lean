import AdS5CFT4.Gauge.AxionPlasmaGeometry
/-! Actual UV proper-FG Einstein/dilaton equations in AdS units L=1.
The scalar axion-gradient trace anomaly is computed later from
conditional asymptotic jets of these original equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real AdS5CFT4.Gauge.MagneticWall AdS5CFT4.Gauge.MagneticHot
open scoped ContDiff
theorem actual_full_mixed {a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell 1 m φ a)(rp:0<r)(i:Ax):
    acceleration m r i+theta m r*slopes m r i=4-(if i=1 then axMass m φ a r/2 else 0):=by
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  have H:=h.einstein r rp (some i) (some i)
  have T:(∑j:Ax,slopes m r j)=theta m r:=by simp [slopes,theta,Fin.sum_univ_four];ring
  rw [ricci_ff,T] at H
  fin_cases i <;>simp [source,dilGradient,axGradient,factors,slopes,acceleration,grid,diag] at H ⊢
  · apply mul_right_cancel₀ (b:=(m.n r)^2) (pow_ne_zero _ n.ne')
    linear_combination H
  · apply mul_right_cancel₀ (b:=(m.z r)^2) (pow_ne_zero _ z.ne')
    unfold axMass
    calc
      _=4*m.z r^2-exp (2*φ r)*a*a/2:=by linear_combination -H
      _=_:=by field_simp [z.ne']
  · apply mul_right_cancel₀ (b:=(m.w r)^2) (pow_ne_zero _ w.ne')
    linear_combination -H
  · apply mul_right_cancel₀ (b:=(m.w r)^2) (pow_ne_zero _ w.ne')
    linear_combination -H
theorem actual_radial_constraint {a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell 1 m φ a)(rp:0<r):
    deriv (lnD m.n) r+deriv (lnD m.z) r+2*deriv (lnD m.w) r+
      (lnD m.n r)^2+(lnD m.z r)^2+2*(lnD m.w r)^2-4= -(deriv φ r)^2/2:=by
  have T:=h.einstein r rp none none
  rw [ricci_rr] at T
  simp [source,dilGradient,axGradient,grid,diag,slopes,acceleration,Fin.sum_univ_four] at T
  linear_combination -T
theorem actual_dil_row {a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell 1 m φ a)(rp:0<r):
    deriv (deriv φ) r+theta m r*deriv φ r=axMass m φ a r:=by
  obtain ⟨N,Z,W,F⟩:=h.reg.jets r rp
  have V:=actual_volume_jet h.reg rp
  have D:ContDiffAt ℝ 1 (deriv φ) r:=(F.fderiv_right (by decide)).clm_apply (g:=fun _=>(1:ℝ)) contDiffAt_const
  have J:=((V.mul (D.differentiableAt (by decide)).hasDerivAt)).deriv
  have E:deriv (dilFlux m φ) r=volume4 m r*axMass m φ a r:=(h.dilaton r rp).deriv
  change deriv (volume4 m * deriv φ) r=volume4 m r*axMass m φ a r at E
  rw [J] at E
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  have P:0<volume4 m r:=by unfold volume4;positivity
  apply mul_left_cancel₀ P.ne'
  linear_combination E
def scalarCurvature(m:Warp)(r:ℝ):ℝ:=
  ∑i:Dir,ric (factors m r) (slopes m r) (acceleration m r) i i/diag (factors m r) i
theorem original_curvature_trace {a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell 1 m φ a)(rp:0<r):
    scalarCurvature m r= -20+(deriv φ r)^2/2+axMass m φ a r/2:=by
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  have R:=actual_radial_constraint h rp
  have N:=actual_full_mixed h rp (0:Ax)
  have Z:=actual_full_mixed h rp (1:Ax)
  have W:=actual_full_mixed h rp (2:Ax)
  have T:(∑j:Ax,slopes m r j)=theta m r:=by simp [slopes,theta,Fin.sum_univ_four];ring
  unfold scalarCurvature
  rw [Fintype.sum_option,ricci_rr]
  simp_rw [ricci_ff,T]
  norm_num [factors,diag,slopes,acceleration,Fin.sum_univ_four] at N Z W ⊢
  field_simp [n.ne',z.ne',w.ne']
  change deriv (fun t=>lnD m.n t) r+deriv (fun t=>lnD m.z t) r+2*deriv (fun t=>lnD m.w t) r+
    (lnD m.n r)^2+(lnD m.z r)^2+2*(lnD m.w r)^2-4= -(deriv φ r)^2/2 at R
  nlinarith only [R,N,Z,W]
def onShellBulk(m:Warp)(φ:ℝ→ℝ)(a r:ℝ):ℝ:=
    volume4 m r*(scalarCurvature m r+12-(deriv φ r)^2/2-axMass m φ a r/2)
theorem actual_bulk_action_density {a r:ℝ}{m:Warp}{φ:ℝ→ℝ}(h:OnShell 1 m φ a)(rp:0<r):
    onShellBulk m φ a r= -8*volume4 m r:=by
  unfold onShellBulk;rw [original_curvature_trace h rp];ring
#print axioms actual_full_mixed
#print axioms actual_radial_constraint
#print axioms actual_dil_row
#print axioms actual_bulk_action_density
end AdS5CFT4.Gauge.AxionPlasma
