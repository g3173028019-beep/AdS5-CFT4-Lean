import AdS5CFT4.Gauge.FluidShockTensor
/-! Actual normalized velocity and ordinary jets in the
physical v∈(0,1) parametrization of the shock. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real
def b(v:ℝ):ℝ:=sqrt (1-v^2)
def wOf(v:ℝ):ℝ:=v/b v
theorem bpos {v:ℝ}(hv:0<v)(hv1:v<1):0<b v:=by
  unfold b
  apply sqrt_pos.mpr
  nlinarith only [mul_pos (sub_pos.mpr hv1) (show 0<1+v by positivity)]
theorem bsq{v:ℝ}(hv:0<v)(hv1:v<1):b v^2=1-v^2:=by unfold b;rw [sq_sqrt (sqrt_pos.mp (bpos hv hv1)).le]
theorem wOf_pos {v:ℝ}(hv:0<v)(hv1:v<1):0<wOf v:=div_pos hv (bpos hv hv1)
theorem actual_γ {v:ℝ}(hv:0<v)(hv1:v<1):γ (wOf v)=1/b v:=by
  have P:=bpos hv hv1
  have S:γ (wOf v)^2=(1/b v)^2:=by
    rw [γsq]
    unfold wOf
    field_simp [P.ne']
    nlinarith only [bsq hv hv1]
  exact (sq_eq_sq₀ (γpos _).le (by positivity)).mp S
theorem actual_velocity {v:ℝ}(hv:0<v)(hv1:v<1):wOf v/γ (wOf v)=v:=by
  rw [actual_γ hv hv1]
  unfold wOf
  field_simp [(bpos hv hv1).ne']
theorem actual_wOf_jet {v:ℝ}(hv:0<v)(hv1:v<1):
    HasDerivAt wOf (1/(b v)^3) v:=by
  have D:=((hasDerivAt_pow 2 v).const_sub 1).sqrt (by exact (sqrt_pos.mp (bpos hv hv1)).ne')
  unfold wOf
  apply ((hasDerivAt_id' v).div D (bpos hv hv1).ne').congr_deriv
  change (1*b v-v*(-(2*v^(2-1))/(2*b v)))/(b v)^2=_
  norm_num
  field_simp [(bpos hv hv1).ne']
  nlinarith only [bsq hv hv1]
theorem actual_v_flux {v d p η:ℝ}(hv:0<v)(hv1:v<1):
    stress (wOf v) d p η 1 0=v/(1-v^2)*(4*p-4*η*d/3) ∧
      stress (wOf v) d p η 1 1=(4*v^2/(1-v^2)+1)*p-4*η*d/(3*(1-v^2)):=by
  have E:=actual_fluxes (wOf v) d p η
  rw [E.1,E.2,actual_γ hv hv1]
  unfold wOf
  rw [div_pow,div_pow,bsq hv hv1]
  constructor
  · have Q:(1/b v)*(v/b v)=v/(1-v^2):=by rw [←bsq hv hv1];ring
    rw [Q]
  · field_simp [(sqrt_pos.mp (bpos hv hv1)).ne'] <;>ring
#print axioms actual_γ
#print axioms actual_velocity
#print axioms actual_wOf_jet
#print axioms actual_v_flux
end AdS5CFT4.Gauge.FluidShock
