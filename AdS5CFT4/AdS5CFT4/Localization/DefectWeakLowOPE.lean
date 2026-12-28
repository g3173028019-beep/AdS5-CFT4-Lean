import AdS5CFT4.Localization.DefectWeakWard
import AdS5CFT4.SUSY.DefectLineFreeOPE
/-! Actual weak-coupling reduced OPE at the finite-rank tree point.
The physical long block has a pole 1/(1−Δ) near Δ=1. Work with
the normalized analytic residue at that bound, so the coefficient
is a candidate limiting C_1²/(Δ_1−1), NOT the tree C_1² itself.
The uniqueness of such a near-bound family is separate physical
input; the following two asymptotic coefficients are exact. -/
noncomputable section
open Real Filter
open scoped Topology ENNReal
namespace AdS5CFT4.Localization.DefectWeak
open AdS5CFT4.SUSY.DefectLine AdS5CFT4.SUSY.DefectLine.SignAudit AdS5CFT4.SUSY.Blocks

def rem(c x:ℝ):ℝ:=freeF x-x-(1+c)*shortF x
def up:=gauss 2 3 6
def uH(x:ℝ):ℝ:=(up.sum (x:ℂ)).re
def unitResidue(x:ℝ):ℝ:= -x^2*uH x
def afterNear(c x:ℝ):ℝ:=rem c x-(1-c)/2*unitResidue x
lemma uRad:1≤up.radius:=gauss_radius _ _ _ (regN 6 (by decide))
lemma uPos0:‖(0:ℂ)‖ₑ<up.radius:=by simpa only [enorm_zero] using zero_lt_one.trans_le uRad
lemma uCoeff0:up.coeff 0=1:=by
  rw [←sum_at_zero up uPos0];exact gauss_normalization _ _ _
lemma uCoeff1:up.coeff 1=1:=by
  have E:=gauss_step 2 3 6 (regN 6 (by decide)) 0
  change ((0:ℂ)+1)*(6+(0:ℂ))*up.coeff (0+1)=(2+(0:ℂ))*(3+(0:ℂ))*up.coeff 0 at E
  rw [uCoeff0] at E
  norm_num at E
  exact E
lemma uH0:uH 0=1:=by simp [uH,up,gauss_normalization]
lemma uH_jet:HasDerivAt uH 1 0:=by
  have E:HasDerivAt up.sum ((slope up).sum 0) (0:ℂ):=slope_deriv up uPos0
  have H:=E.real_of_complex
  rw [sum_at_zero _ (uPos0.trans_le (slope_radius _)),slope_coeff,uCoeff1] at H
  change HasDerivAt uH _ 0 at H
  simpa using H
lemma unit_slope:Tendsto (fun x:ℝ↦(uH x-1)/x) (𝓝[>]0) (𝓝 1):=by
  simpa [uH0,div_eq_mul_inv,mul_comm] using uH_jet.tendsto_slope_zero_right
lemma short_slope:Tendsto (fun x:ℝ↦(bH x-1)/x) (𝓝[>]0) (𝓝 (1/2)):=by
  have H:bHp 0=(1:ℝ)/2:=bHp0
  rw [←H]
  simpa [bH0,div_eq_mul_inv,mul_comm] using (b_jet (x:=0) (by norm_num)).tendsto_slope_zero_right

theorem leading_near_coeff(c:ℝ):
    Tendsto (fun x:ℝ↦rem c x/x^2) (𝓝[>]0) (𝓝 (-(1-c)/2)):=by
  have D:ContinuousAt (fun x:ℝ↦(1:ℝ)-x) 0:=continuousAt_const.sub continuousAt_id
  have H:ContinuousAt (fun x:ℝ↦1/(1-x)) 0:=continuousAt_const.div D (show (1:ℝ)-0≠0 by norm_num)
  have A:Tendsto (fun x:ℝ↦1/(1-x)) (𝓝[>]0) (𝓝 1):=by simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have B:=(short_slope.const_mul (1+c)).sub A
  have Q:(1+c)*(1/2)-1=-(1-c)/2:=by ring
  rw [Q] at B
  apply B.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  unfold rem freeF shortF
  field_simp [X.1.ne',sub_ne_zero.mpr X.2.ne]
  ring

theorem afterNear_scaled(c:ℝ){x:ℝ}(X:x≠0)(U:x≠1):
    afterNear c x/x^3=(1+c)*(bTail x/x^2)-1/(1-x)+(1-c)/2*((uH x-1)/x):=by
  unfold afterNear rem freeF shortF unitResidue bTail
  field_simp [X,sub_ne_zero.mpr U.symm];ring
theorem next_long_coeff(c:ℝ):
    Tendsto (fun x:ℝ↦afterNear c x/x^3) (𝓝[>]0) (𝓝 (-(1+c)/5)):=by
  have D:ContinuousAt (fun x:ℝ↦(1:ℝ)-x) 0:=continuousAt_const.sub continuousAt_id
  have H:ContinuousAt (fun x:ℝ↦1/(1-x)) 0:=continuousAt_const.div D (show (1:ℝ)-0≠0 by norm_num)
  have A:Tendsto (fun x:ℝ↦1/(1-x)) (𝓝[>]0) (𝓝 1):=by simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have B:=((bTail_limit.const_mul (1+c)).sub A).add (unit_slope.const_mul ((1-c)/2))
  have Q:(1+c)*(3/10)-1+(1-c)/2*1=-(1+c)/5:=by ring
  rw [Q] at B
  apply B.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  exact (afterNear_scaled c X.1.ne' X.2.ne).symm

#print axioms leading_near_coeff
#print axioms next_long_coeff
end AdS5CFT4.Localization.DefectWeak
