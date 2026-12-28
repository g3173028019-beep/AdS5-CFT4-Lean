import AdS5CFT4.Gauge.AxionIRThermal
/-! Bind the real proper-radial solution to the conventional
anisotropic IR areal blackening factor, including the true
coordinate Jacobian. No assumption of a global UV completion. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionIR
open Real
def blackening(h r:ℝ):ℝ:=1-(h/r)^(11/3:ℝ)
theorem actual_blackening {h:ℝ}(hh:0<h)(ρ:ℝ):
    blackening h (w h ρ)=x ρ^2:=by
  have W:=w_pos hh ρ
  have C:0<cosh (c*ρ):=cosh_pos _
  have P:0<cosh (c*ρ)^(6/11:ℝ):=rpow_pos_of_pos C _
  have R:h/w h ρ=(cosh (c*ρ)^(6/11:ℝ))⁻¹:=by
    unfold w
    field_simp [hh.ne',P.ne']
  unfold blackening x
  rw [R,inv_rpow P.le,←rpow_mul C.le,show (6/11:ℝ)*(11/3)=2 by ring,rpow_two]
  have E:=cosh_sq_sub_sinh_sq (c*ρ)
  calc
    1-(cosh (c*ρ)^2)⁻¹=(cosh (c*ρ)^2-1)/cosh (c*ρ)^2:=by field_simp [C.ne']
    _=sinh (c*ρ)^2/cosh (c*ρ)^2:=by rw [show cosh (c*ρ)^2-1=sinh (c*ρ)^2 by linarith [E]]
    _=(sinh (c*ρ)/cosh (c*ρ))^2:=by rw [div_pow]
theorem actual_areal_metric {h ρ:ℝ}(hh:0<h)(hr:0<ρ)(a dρ dt dz dx dy:ℝ):
    let r:=w h ρ
    let dr:=deriv (w h) ρ*dρ
    dρ^2-(n h ρ)^2*dt^2+(z a h ρ)^2*dz^2+(w h ρ)^2*(dx^2+dy^2)=
      dr^2/(κ^2*r^2*blackening h r)-r^2*blackening h r*dt^2+
        (z a h ρ)^2*dz^2+r^2*(dx^2+dy^2):=by
  dsimp only
  rw [(w_jet h ρ).deriv,actual_blackening hh]
  unfold n
  field_simp [kpos.ne',(w_pos hh ρ).ne',(x_pos hr).ne'] <;>ring
theorem actual_z_power {h:ℝ}(hh:0<h)(a ρ:ℝ):
    z a h ρ^2=exp (-φ0 a)*(w h ρ)^(4/3:ℝ):=by
  unfold z φ
  have E:exp (-(φ0 a+2/3*log (w h ρ))/2)^2=
    exp (-φ0 a)*exp (-(2/3)*log (w h ρ)):=by
    rw [pow_two,←exp_add,show -(φ0 a+2/3*log (w h ρ))/2+
      -(φ0 a+2/3*log (w h ρ))/2= -φ0 a+(-(2/3))*log (w h ρ) by ring,exp_add]
  rw [mul_pow,E,show (w h ρ)^2=(w h ρ)^(2:ℝ) by norm_num,
    show (-(2/3))*log (w h ρ)=log (w h ρ)*(-(2/3:ℝ)) by ring,
    ←rpow_def_of_pos (w_pos hh ρ),mul_left_comm,←rpow_add (w_pos hh ρ)]
  congr 1
  norm_num
#print axioms actual_blackening
#print axioms actual_areal_metric
#print axioms actual_z_power
end AdS5CFT4.Gauge.AxionIR
