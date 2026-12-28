import AdS5CFT4.Localization.BlackStringThermal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! True homogeneous Euclidean D(-1) scalar harmonic Green
kernel outside a nonextremal planar black D3 horizon.
The previous actual static Euclidean volume form is used:
P=√g₅ g^{rr}=r(r⁴−H⁴)/L⁵. Unit source has -P G'=1.
The uncut homogeneous solution is known to have a horizon
log singularity; here the physical exterior shell will be
glued to a constant regular inner solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalInstanton
open Real Filter Set AdS5CFT4.Moduli.Black
open AdS5CFT4.Localization.BlackStringThermal (volumeDensity volume_form)
open scoped Topology
def P(L H r:ℝ):ℝ:=r*(r^4-H^4)/L^5
theorem P_pos {L H r:ℝ}(hL:0<L)(hH:0<H)(hr:H<r):
    0<P L H r:=by
  have R:=lt_trans hH hr
  have A:=pow_lt_pow_left₀ hr hH.le (by norm_num:4≠0)
  unfold P
  exact div_pos (mul_pos R (sub_pos.mpr A)) (by positivity)
theorem actual_P {L H r:ℝ}(hL:0<L)(hH:0<H)(hr:H<r):
    volumeDensity L H r*lapse L H r=P L H r:=by
  rw [volume_form hL hH.le hr,lapse,P]
  field_simp [hL.ne',(lt_trans hH hr).ne']
def logArg(H r:ℝ):ℝ:=1-H^4/r^4
def green(L H r:ℝ):ℝ:= -(L^5)/(4*H^4)*log (logArg H r)
theorem arg_range {H r:ℝ}(hH:0<H)(hr:H<r):logArg H r∈Ioo (0:ℝ) 1:=by
  have R:=lt_trans hH hr
  have B:0<H^4/r^4:=by positivity
  have A:=pow_lt_pow_left₀ hr hH.le (by norm_num:4≠0)
  unfold logArg
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr A),by linarith⟩
theorem Green_positive {L H r:ℝ}(hL:0<L)(hH:0<H)(hr:H<r):0<green L H r:=by
  have A:=arg_range hH hr
  have B:=log_neg A.1 A.2
  unfold green
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hL 5)) (by positivity)) B
theorem logArg_jet(H:ℝ){r:ℝ}(hr:0<r):
    HasDerivAt (logArg H) (4*H^4/r^5) r:=by
  have A:=((hasDerivAt_const r (H^4))).div ((hasDerivAt_id r).pow 4) (pow_ne_zero _ hr.ne')
  have B:=A.const_sub 1
  convert B using 1
  · rfl
  · change 4*H^4/r^5= -((0*r^4-H^4*(4*r^3*1))/((r^4)^2))
    field_simp [hr.ne'];ring
theorem green_jet {L H r:ℝ}(hL:0<L)(hH:0<H)(hr:H<r):
    HasDerivAt (green L H) (-1/P L H r) r:=by
  have R:=lt_trans hH hr
  have A:=arg_range hH hr
  have C:=((logArg_jet H R).log A.1.ne').const_mul (-(L^5)/(4*H^4))
  convert C using 1
  · rfl
  unfold P logArg
  have D:r^4-H^4≠0:=(sub_pos.mpr (pow_lt_pow_left₀ hr hH.le (by norm_num:4≠0))).ne'
  field_simp [hL.ne',hH.ne',R.ne',D]
theorem actual_flux {L H r:ℝ}(hL:0<L)(hH:0<H)(hr:H<r):
    P L H r*deriv (green L H) r= -1:=by
  rw [(green_jet hL hH hr).deriv]
  field_simp [(P_pos hL hH hr).ne']
theorem monotone_green {L H:ℝ}(hL:0<L)(hH:0<H):
    StrictAntiOn (green L H) (Ioi H):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioi H)
  · intro r hr
    exact (green_jet hL hH hr).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    rw [(green_jet hL hH hr).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (P_pos hL hH hr)
#print axioms actual_P
#print axioms green_jet
#print axioms actual_flux
end AdS5CFT4.Gauge.ThermalInstanton
