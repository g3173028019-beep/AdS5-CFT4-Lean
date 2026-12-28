import AdS5CFT4.Gauge.CCLPFixedMetric
/-! Actual equal-spin lapse derivative and selected outer simple
Killing horizon surface gravity. Standard local geometric formula
κ²=lim g^{xx}(∂x N²)^2/(4N²) supplied, with actual co-rotating norm;
at the horizon fixed Ω_H and locally minimizing angular shift have
identical first jet. All coefficients obtained from original metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real Filter
open scoped Topology
def px(b mv x:ℝ):ℝ:=2*R b x*(1+x)+(R b x)^2-2*mv
def tempN(b qv x:ℝ):ℝ:=x^2*(1+2*x+2*b^2)-(b^2+qv)^2
def temperature(b qv x:ℝ):ℝ:=tempN b qv x/(2*π*sqrt x*areaN b qv x)
def surfGravity (b qv mv x:ℝ):ℝ:=sqrt ((X b)^2*cap b qv mv x*
  (px b mv x/((X b)^2*R b x*cap b qv mv x))^2)

theorem actual_P_derivative (b qv mv x:ℝ):
    HasDerivAt (horizonP b qv mv) (px b mv x) x:=by
  have S:=(hasDerivAt_id' x).add_const (b^2)
  have T:=(hasDerivAt_id' x).const_add 1
  have U:=(((S.fun_pow 2).mul T).add_const (qv^2)).add_const (2*b^2*qv)
  apply (U.sub ((hasDerivAt_id' x).const_mul (2*mv))).congr_deriv
  unfold px R
  ring

theorem temp_horizon_identity(b qv mv x:ℝ)(hor:horizonP b qv mv x=0):
    tempN b qv x=x*px b mv x:=by
  unfold horizonP at hor
  unfold tempN px R
  linear_combination -hor

theorem cap_differentiable {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0):
    DifferentiableAt ℝ (cap b qv mv) x:=by
  have H:DifferentiableAt ℝ (R b) x:=by unfold R;fun_prop
  have J:DifferentiableAt ℝ (FF b qv mv) x:=by
    unfold FF;exact (((differentiableAt_const _).mul H).sub (differentiableAt_const _))
  have Dd:DifferentiableAt ℝ (D b) x:=H.div_const _
  have Kd:DifferentiableAt ℝ (K b qv mv) x:=by
    unfold K
    exact ((differentiableAt_const _).div (H.mul_const _) (mul_ne_zero Rn Xn)).add
      (((J.mul_const _).div (H.pow 2) (pow_ne_zero _ Rn)).div_const _)
  exact Dd.add Kd

theorem actual_horizon_lapse_jet {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0)
    (Cn:cap b qv mv x≠0)(hor:horizonP b qv mv x=0):
    HasDerivAt (lapse2 b qv mv) (px b mv x/((X b)^2*R b x*cap b qv mv x)) x:=by
  have H:DifferentiableAt ℝ (R b) x:=by unfold R; fun_prop
  have C:=cap_differentiable Xn Rn (qv:=qv) (mv:=mv)
  have N:ContinuousAt (R b) x:=H.continuousAt
  have M:ContinuousAt (cap b qv mv) x:=C.continuousAt
  have E:lapse2 b qv mv=ᶠ[𝓝 x](fun x=>horizonP b qv mv x/((X b)^2*R b x*cap b qv mv x)):=by
    filter_upwards [N.eventually_ne Rn,M.eventually_ne Cn] with z Rz Cz
    exact actual_lapse2 Xn Rz Cz
  have Z:HasDerivAt (fun x=>(X b)^2*R b x*cap b qv mv x) _ x:=
    (H.hasDerivAt.const_mul ((X b)^2)).mul C.hasDerivAt
  have W:= (actual_P_derivative b qv mv x).div Z
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Xn) Rn) Cn)
  apply (W.congr_of_eventuallyEq E).congr_deriv
  rw [hor]
  field_simp [Xn,Rn,Cn]
  simp

theorem original_surface_gravity {b qv mv x:ℝ}(bp:0<b)(bu:b<1)(qp:0<qv)(xp:0<x)
    (hor:horizonP b qv mv x=0)(outer:0<px b mv x):
    surfGravity b qv mv x=tempN b qv x/(sqrt x*areaN b qv x) :=by
  have Xp:=Xpos bp bu
  have Rn:0<R b x:=by unfold R;positivity
  have Np:0<areaN b qv x:=by unfold areaN;positivity
  rw [surfGravity,cap_on_horizon Xp.ne' Rn.ne' xp hor,temp_horizon_identity b qv mv x hor]
  rw [←sqrt_sq (show 0≤x*px b mv x/(sqrt x*areaN b qv x) by positivity)]
  congr 1
  field_simp [Xp.ne',Rn.ne',Np.ne',xp.ne',sqrt_ne_zero'.2 xp]
  rw [sq_sqrt xp.le]

theorem actual_outside_norm_ratio {b qv mv x:ℝ}(Xn:X b≠0)(Rn:R b x≠0)(Cn:cap b qv mv x≠0)
    (Pn:horizonP b qv mv x≠0):
    (1/xMetric b qv mv x)/(4*lapse2 b qv mv x)=(X b)^2*cap b qv mv x:=by
  rw [actual_lapse2 Xn Rn Cn]
  unfold xMetric
  field_simp [Xn,Rn,Cn,Pn]

theorem actual_kappa_temperature {b qv mv x:ℝ}(bp:0<b)(bu:b<1)(qp:0<qv)(xp:0<x)
    (hor:horizonP b qv mv x=0)(outer:0<px b mv x):
    temperature b qv x=surfGravity b qv mv x/(2*π):=by
  rw [original_surface_gravity bp bu qp xp hor outer,temperature]
  ring

#print axioms actual_P_derivative
#print axioms actual_horizon_lapse_jet
#print axioms original_surface_gravity
#print axioms actual_kappa_temperature
end AdS5CFT4.Gauge.CCLPFixed
