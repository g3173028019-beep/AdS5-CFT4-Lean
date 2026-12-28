import AdS5CFT4.Moduli.ThermalDualGiantLegendre
/-! The true fixed-charge static radial force of the thermal
dual giant and its displacement from the zero-temperature
BPS radius. At every positive black mass for which y=p is
exterior, the actual derivative at that radius is strictly
positive, so the old radius cannot remain an extremum. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalDualGiant
open Real Set Filter
open scoped Topology
open GlobalBlackNull

def rad(μ y p:ℝ):ℝ:=lapse μ y*(y^3+p^2)
def radD(μ y p:ℝ):ℝ:=lapseD μ y*(y^3+p^2)+lapse μ y*(3*y^2)
def radDD(μ y p:ℝ):ℝ:=(-2*μ/y^3)*(y^3+p^2)+2*lapseD μ y*(3*y^2)+lapse μ y*(6*y)
def force(μ y p:ℝ):ℝ:=radD μ y p/(2*sqrt (rad μ y p))-2*y
def curv(μ y p:ℝ):ℝ:=radDD μ y p/(2*sqrt (rad μ y p))-radD μ y p^2/(4*(sqrt (rad μ y p))^3)-2

theorem rad_derivative{μ y p:ℝ}(yp:0<y):HasDerivAt (fun u=>rad μ u p) (radD μ y p) y:=by
  have D:=(lapse_jet μ yp.ne').mul (((hasDerivAt_id' y).pow 3).add_const (p^2))
  unfold rad radD
  apply D.congr_deriv
  simp only [Pi.pow_apply];norm_num <;>ring

theorem lapseD_jet{μ y:ℝ}(yp:0<y):HasDerivAt (lapseD μ) (-2*μ/y^3) y:=by
  have D:=((hasDerivAt_const y μ).div ((hasDerivAt_id' y).pow 2) (pow_ne_zero _ yp.ne')).const_add 1
  unfold lapseD
  apply D.congr_deriv
  simp only [Pi.pow_apply];norm_num
  field_simp [yp.ne'] <;>ring

theorem radD_derivative{μ y p:ℝ}(yp:0<y):HasDerivAt (fun u=>radD μ u p) (radDD μ y p) y:=by
  have Y:=(hasDerivAt_id' y)
  have D:=((lapseD_jet (μ:=μ) yp).mul ((Y.pow 3).add_const (p^2))).add
    ((lapse_jet μ yp.ne').mul ((Y.pow 2).const_mul 3))
  unfold radD radDD
  apply D.congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply]
  norm_num;ring

theorem actual_force{μ y yh p:ℝ}(yp:0<y)(Fp:0<lapse μ y):
    HasDerivAt (fun u=>energyStatic μ u yh p) (force μ y p) y:=by
  have A:0<rad μ y p:=by unfold rad;positivity
  have D:=((rad_derivative (μ:=μ) (p:=p) yp).sqrt A.ne').sub (rr_derivative y yh)
  exact D

theorem actual_curvature{μ y p:ℝ}(yp:0<y)(Fp:0<lapse μ y):
    HasDerivAt (fun u=>force μ u p) (curv μ y p) y:=by
  have A:0<rad μ y p:=by unfold rad;positivity
  have S:0<sqrt (rad μ y p):=sqrt_pos.mpr A
  have D:=((radD_derivative (μ:=μ) (p:=p) yp).div
    (((rad_derivative (μ:=μ) (p:=p) yp).sqrt A.ne').const_mul 2) (by positivity)).sub
      ((hasDerivAt_id' y).const_mul 2)
  unfold force curv
  apply D.congr_deriv
  try simp only [Pi.mul_apply]
  field_simp [S.ne'] <;>ring

theorem BPS_rad{p:ℝ}(pp:0<p):rad 0 p p=(p*(1+p))^2:=by
  unfold rad lapse
  simp;ring
theorem BPS_radD{p:ℝ}:radD 0 p p=4*p^2*(1+p):=by
  unfold radD lapse lapseD
  simp;ring
theorem BPS_radDD{p:ℝ}:radDD 0 p p=6*p+12*p^2:=by
  unfold radDD lapse lapseD
  simp;ring
theorem BPS_force{p:ℝ}(pp:0<p):force 0 p p=0:=by
  unfold force
  rw [BPS_rad pp,BPS_radD,sqrt_sq (by positivity)]
  field_simp [pp.ne',show 1+p≠0 by positivity] <;>ring
theorem BPS_curv{p:ℝ}(pp:0<p):curv 0 p p=1/(1+p):=by
  unfold curv
  rw [BPS_rad pp,BPS_radD,BPS_radDD,sqrt_sq (by positivity)]
  field_simp [pp.ne',show 1+p≠0 by positivity] <;>ring

theorem positive_T_moves_BPS{μ p:ℝ}(mp:0 < μ)(pp:0<p)(Fp:0<lapse μ p):
    0<force μ p p:=by
  have M:μ<p*(1+p):=by
    unfold lapse at Fp
    have H:μ/p<1+p:=by linarith
    nlinarith [(div_lt_iff₀ pp).mp H]
  have R:rad μ p p=p*(1+p)*(p*(1+p)-μ):=by
    unfold rad lapse
    field_simp [pp.ne'] <;>ring
  have D:radD μ p p=4*p^2*(1+p)+μ*(1-2*p):=by
    unfold radD lapseD lapse
    field_simp [pp.ne'] <;>ring
  have A:0<rad μ p p:=by rw [R];positivity
  have S:sqrt (rad μ p p)≤ p*(1+p)-μ/2:=by
    have H:0≤ p*(1+p)-μ/2:=by linarith [M,show 0≤ p*(1+p) by positivity]
    apply (sq_le_sq₀ (sqrt_nonneg _) H).mp
    rw [sq_sqrt A.le,R]
    nlinarith only [sq_nonneg μ]
  unfold force
  apply sub_pos.mpr
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [D]
  nlinarith only [mul_le_mul_of_nonneg_left S (show 0≤4*p by positivity),mp]

theorem actual_BPS_not_stationary{μ p yh:ℝ}(mp:0 < μ)(pp:0<p)(Fp:0<lapse μ p):
    0<deriv (fun y=>energyStatic μ y yh p) p:=by
  rw [(actual_force pp Fp (p:=p) (yh:=yh)).deriv]
  exact positive_T_moves_BPS mp pp Fp

#print axioms actual_force
#print axioms actual_curvature
#print axioms BPS_curv
#print axioms actual_BPS_not_stationary
end AdS5CFT4.Moduli.ThermalDualGiant
