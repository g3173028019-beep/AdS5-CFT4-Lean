import AdS5CFT4.Localization.WilsonFiniteLengthAngleLimit
/-! Exact evaluation of the limiting angular measure, independently
from the period asymptotics: θ∞=2 arctan sqrt[(A−1)/A].
Here cosθ∞=(2A−1)^{-1} including the BPS value A=1. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength
local notation "posZero" => 𝓝[>] (0:ℝ)

def angularR(a w:ℝ):ℝ:=Real.sqrt (2*a-1+w^2)
def angularC(a:ℝ):ℝ:=Real.sqrt ((a-1)/a)
def angularV(a w:ℝ):ℝ:=w/angularR a w
def anglePrim(a w:ℝ):ℝ:=Real.arctan (angularC a*angularV a w)
def thetaInfinity(a:ℝ):ℝ:=2*Real.arctan (angularC a)

lemma angularR_pos{a:ℝ}(A:1≤a)(w:ℝ):0<angularR a w:=Real.sqrt_pos.2 (by nlinarith [A,sq_nonneg w])
lemma angularR_sq{a:ℝ}(A:1≤a)(w:ℝ):angularR a w^2=2*a-1+w^2:=Real.sq_sqrt (by nlinarith [A,sq_nonneg w])
lemma angularC_sq{a:ℝ}(A:1≤a):angularC a^2=(a-1)/a:=Real.sq_sqrt (div_nonneg (sub_nonneg.2 A) (zero_lt_one.trans_le A).le)
lemma angularC_gain{a:ℝ}(A:1≤a):a*angularC a=Real.sqrt (a*(a-1)):=by
  have H:0<a:=zero_lt_one.trans_le A
  apply (sq_eq_sq₀ (by unfold angularC;positivity) (Real.sqrt_nonneg _)).1
  rw [mul_pow,angularC_sq A,Real.sq_sqrt (mul_nonneg H.le (sub_nonneg.2 A))]
  field_simp [H.ne']

lemma angularR_deriv{a:ℝ}(A:1≤a)(w:ℝ):
    HasDerivAt (angularR a) (w/angularR a w) w:=by
  have H:HasDerivAt (fun z:ℝ=>2*a-1+z^2) (2*w) w:=by
    simpa using ((hasDerivAt_id' w).pow 2).const_add (2*a-1)
  have J:=H.sqrt (show 2*a-1+w^2≠0 by nlinarith [sq_nonneg w])
  change HasDerivAt (angularR a) (2*w/(2*angularR a w)) w at J
  rw [show 2*w/(2*angularR a w)=w/angularR a w by ring] at J
  exact J

lemma angularV_deriv{a:ℝ}(A:1≤a)(w:ℝ):
    HasDerivAt (angularV a) ((2*a-1)/(angularR a w)^3) w:=by
  have P:=angularR_pos A w
  have H:= (hasDerivAt_id' w).div (angularR_deriv A w) P.ne'
  change HasDerivAt (angularV a) ((1*angularR a w-w*(w/angularR a w))/(angularR a w)^2) w at H
  have E:((1*angularR a w-w*(w/angularR a w))/(angularR a w)^2)=(2*a-1)/(angularR a w)^3:=by
    field_simp [P.ne']
    nlinarith [angularR_sq A w]
  rwa [E] at H

lemma anglePrim_D{a:ℝ}(A:1≤a)(w:ℝ):
    HasDerivAt (anglePrim a) (Real.sqrt (a*(a-1))*angleLimitRow a w) w:=by
  have P:=angularR_pos A w
  have H:0<a:=zero_lt_one.trans_le A
  have B:0<a+w^2:=by positivity
  have J:=((angularV_deriv A w).const_mul (angularC a)).arctan
  change HasDerivAt (anglePrim a) (1/(1+(angularC a*angularV a w)^2)*(angularC a*((2*a-1)/(angularR a w)^3))) w at J
  have F:1+(angularC a*angularV a w)^2=(2*a-1)*(a+w^2)/(a*angularR a w^2):=by
    unfold angularV
    rw [mul_pow,div_pow,angularC_sq A]
    field_simp [H.ne',P.ne']
    nlinarith [angularR_sq A w]
  have D:0<2*a-1:=by linarith
  have Q:(1/(1+(angularC a*angularV a w)^2)*(angularC a*((2*a-1)/(angularR a w)^3)))=
      Real.sqrt (a*(a-1))*angleLimitRow a w:=by
    rw [F,←angularC_gain A]
    change 1/((2*a-1)*(a+w^2)/(a*angularR a w^2))*(angularC a*((2*a-1)/(angularR a w)^3))=
      a*angularC a*(1/((a+w^2)*angularR a w))
    field_simp [D.ne',B.ne',P.ne',H.ne']
  rwa [Q] at J

lemma angularV_top{a:ℝ}(A:1≤a):Tendsto (angularV a) atTop (𝓝 1):=by
  have H:Tendsto (fun w:ℝ=>(2*a-1)/w^2) atTop (𝓝 0):=by
    have J0:Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    have J:=J0.pow 2
    simpa only [inv_pow,zero_pow (by norm_num:2≠0),mul_zero,←div_eq_mul_inv] using J.const_mul (2*a-1)
  have U:= (Real.continuous_sqrt.continuousAt.tendsto.comp (H.add_const 1)).inv₀ (show Real.sqrt (0+1)≠0 by norm_num)
  norm_num at U
  apply U.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w W
  change (Real.sqrt ((2*a-1)/w^2+1))⁻¹=angularV a w
  have E':(2*a-1)/w^2+1=(2*a-1+w^2)/w^2:=by field_simp [W.ne'] <;> ring
  rw [E',Real.sqrt_div (by nlinarith [sq_nonneg w,A]),Real.sqrt_sq W.le]
  unfold angularV angularR
  rw [inv_div]

lemma anglePrim_top{a:ℝ}(A:1≤a):Tendsto (anglePrim a) atTop (𝓝 (Real.arctan (angularC a))):=by
  have H:=Real.continuous_arctan.continuousAt.tendsto.comp ((angularV_top A).const_mul (angularC a))
  rw [mul_one] at H
  exact H

lemma anglePrim_zero(a:ℝ):anglePrim a 0=0:=by simp [anglePrim,angularV]

lemma theta_value{a:ℝ}(A:1≤a):
    Real.sqrt (a*(a-1))*∫w in Ioi (0:ℝ),angleLimitRow a w=Real.arctan (angularC a):=by
  rw [←integral_const_mul]
  have H:Continuous (anglePrim a):=by
    unfold anglePrim angularV
    have J:Continuous (angularR a):=by unfold angularR;fun_prop
    exact Real.continuous_arctan.comp (continuous_const.mul (continuous_id.div J (fun w=>(angularR_pos A w).ne')))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (a:=(0:ℝ)) H.continuousAt.continuousWithinAt
    (fun w _=>anglePrim_D A w) _ (anglePrim_top A),anglePrim_zero,sub_zero]
  intro w _
  unfold angleLimitRow
  positivity [show 0<a by linarith,show 0<2*a-1+w^2 by nlinarith [sq_nonneg w]]

theorem angle_complete{a:ℝ}(A:1≤a):
    Tendsto (fun e=>2*tHalf e a) posZero (𝓝 (thetaInfinity a)):=by
  have H:= (theta_integral_limit A).const_mul 2
  rw [theta_value A] at H
  exact H

theorem cos_angle{a:ℝ}(A:1≤a):
    Real.cos (thetaInfinity a)=1/(2*a-1):=by
  have A':0<a:=zero_lt_one.trans_le A
  unfold thetaInfinity
  rw [Real.cos_two_mul,Real.cos_arctan,div_pow,Real.sq_sqrt (by positivity:0≤1+angularC a^2),angularC_sq A]
  have B:0<1+(a-1)/a:=by positivity
  field_simp [A'.ne',B.ne',show 2*a-1≠0 by linarith]
  ring

#print axioms angle_complete
#print axioms cos_angle
end AdS5CFT4.Localization.WilsonFiniteLength
