import AdS5CFT4.Perturbative.PomeronAngularIBP
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # First strong-coupling correction to the actual fixed-twist slope
No Debye asymptotic is assumed: the exponentially weighted angular
distribution concentrates and two exact IBPs control its second moment.
The opposite semicircle contributes exponentially little even after
multiplication by the coupling scale. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Perturbative.Pomeron
open AdS5CFT4.Localization.LatitudeBesselAngular

def err (x:ℝ):ℝ:=J x (fun t=>s t^2*(1-c t))

theorem point_bound (x t:ℝ) (X:0≤x):
    0≤weight x t*(1-c t)^2∧
    weight x t*(1-c t)^2≤weight x t*(s t^2*(1-c t))+4:=by
  have C:c t≤1:=cos_le_one _
  have CN:-1≤c t:=neg_one_le_cos _
  have W:0<weight x t:=exp_pos _
  constructor
  · positivity
  by_cases H:0≤c t
  · have E:s t^2*(1-c t)-(1-c t)^2=c t*(1-c t)^2:=by
      unfold c s
      linear_combination (1-cos t)*(Real.sin_sq_add_cos_sq t)
    have K:0≤c t*(1-c t)^2:=by positivity
    have D:=mul_le_mul_of_nonneg_left (show (1-c t)^2≤s t^2*(1-c t) by linarith only [E,K]) W.le
    linarith
  · have U:weight x t≤1:=by
      unfold weight
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonneg_of_nonpos X (le_of_not_ge H)
    have V:(1-c t)^2≤4:=by nlinarith [mul_nonneg (sub_nonneg.mpr C) (show 0≤3+c t by linarith)]
    have E:0≤s t^2*(1-c t):=mul_nonneg (sq_nonneg _) (sub_nonneg.mpr C)
    have T:=mul_le_mul U V (sq_nonneg (1-c t)) zero_le_one
    linarith only [T,mul_nonneg W.le E]

theorem err_bound (x:ℝ) (X:0≤x):0≤M x 2∧M x 2≤err x+4*π:=by
  let f:ℝ→ℝ:=fun t=>weight x t*(1-c t)^2
  let g:ℝ→ℝ:=fun t=>weight x t*(s t^2*(1-c t))
  have F:Continuous f:=(weight_cont x).mul ((continuous_const.sub continuous_cos).pow _)
  have G:Continuous g:=(weight_cont x).mul ((continuous_sin.pow _).mul (continuous_const.sub continuous_cos))
  refine ⟨intervalIntegral.integral_nonneg pi_pos.le (fun t _=>(point_bound x t X).1),?_⟩
  have H:=intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le (F.intervalIntegrable _ _)
    ((G.add continuous_const).intervalIntegrable _ _) (fun t _=>(point_bound x t X).2)
  change (∫t in (0:ℝ)..π,f t)≤(∫t in (0:ℝ)..π,g t+4) at H
  rw [intervalIntegral.integral_add (G.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  change (∫t in (0:ℝ)..π,f t)≤(∫t in (0:ℝ)..π,g t)+4*π
  linarith only [H]

theorem negligible_back:Tendsto (fun x:ℝ=>x/I 0 x) atTop (𝓝 0):=by
  have D:0<π/3:=by positivity
  have T:Tendsto (fun x:ℝ=>x*exp (-(1/2)*x)) atTop (𝓝 0):=by
    simpa only [Real.rpow_one,neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)
  have U:=T.const_mul (3/π)
  rw [mul_zero] at U
  apply squeeze_zero' _ _ U
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
    exact div_nonneg X (base_pos X).le
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
    have L:=lower X D (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at L
    calc
      x/I 0 x≤x/((π/3)*exp (x*(1/2))):=div_le_div_of_nonneg_left X (by positivity) L
      _=3/π*(x*exp (-(1/2)*x)):=by
        rw [show -(1/2:ℝ)*x= -(x*(1/2)) by ring,Real.exp_neg]
        field_simp [pi_ne_zero,(exp_pos (x*(1/2))).ne'] <;>ring

theorem M_scaled_second:Tendsto (fun x:ℝ=>x*M x 2/I 0 x) atTop (𝓝 0):=by
  have A: Tendsto (fun x:ℝ=>(I 1 x-I 2 x)/I 0 x) atTop (𝓝 0):=by
    simpa only [sub_div,sub_self] using (angle_ratio_base 1).sub (angle_ratio_base 2)
  have B:=negligible_back.const_mul (4*π)
  rw [mul_zero] at B
  have U:=A.add B
  rw [zero_add] at U
  apply squeeze_zero' _ _ U
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
    exact div_nonneg (mul_nonneg X (err_bound x X).1) (base_pos X).le
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
    have H:=mul_le_mul_of_nonneg_left (err_bound x X).2 X
    rw [mul_add,show x*err x=I 1 x-I 2 x from weighted_error x] at H
    have P:=div_le_div_of_nonneg_right H (base_pos X).le
    simpa only [add_div,mul_div_assoc,mul_comm x (4*π)] using P

theorem moment_identity(x:ℝ):2*M x 1-M x 2=J x (fun t=>s t^2):=by
  have E:(fun t:ℝ=>s t^2)=(fun t=>2*(1-c t)-(1-c t)^2):=by
    funext t;unfold s c;nlinarith [Real.sin_sq_add_cos_sq t]
  rw [E,J_sub x (f:=fun t=>2*(1-c t)) (g:=fun t=>(1-c t)^2)
    (continuous_const.mul (continuous_const.sub continuous_cos))
    ((continuous_const.sub continuous_cos).pow _),J_mul]
  simp [M]

theorem M_scaled_first:Tendsto (fun x:ℝ=>x*M x 1/I 0 x) atTop (𝓝 (1/2)):=by
  have H:=((angle_ratio_base 1).add M_scaled_second).div_const 2
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x X
  change (I 1 x/I 0 x+x*M x 2/I 0 x)/2=x*M x 1/I 0 x
  rw [←sin_moment x,←moment_identity]
  ring

theorem correction13:Tendsto (fun x:ℝ=>x*(I 3 x/I 2 x-1)) atTop (𝓝 (-5/2)):=by
  have H:=(((angle_ratio_base 1).const_mul 2).sub
    (M_scaled_first.add ((angle_ratio_base 2).const_mul 4))).div (angle_ratio_base 2) one_ne_zero
  rw [mul_one,mul_one,show ((2:ℝ)-(1/2+4))/1=-5/2 by norm_num] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (angle_ratio_base 2).eventually (lt_mem_nhds zero_lt_one)] with x X Y
  have P:0<I 0 x:=base_pos X
  have Q:0<I 2 x:=by have Z:0*I 0 x<I 2 x := (lt_div_iff₀ P).mp Y; simpa using Z
  change (2*(I 1 x/I 0 x)-(x*M x 1/I 0 x+4*(I 2 x/I 0 x)))/(I 2 x/I 0 x)=_
  rw [M_one]
  calc
    _=(2*I 1 x-x*(I 0 x-I 1 x)-4*I 2 x)/I 2 x:=by field_simp [P.ne',Q.ne'] <;>ring
    _=(x*(I 0 x-I 2 x)-x*(I 0 x-I 1 x)-x*(I 1 x-I 3 x))/I 2 x:=by
      rw [first_difference,recurrence_13]
    _=_:=by field_simp [Q.ne'] <;>ring

def h0 (x:ℝ):ℝ:=I 3 x/I 2 x+2/x

theorem slope_correction:Tendsto (fun x:ℝ=>x*(h0 x-1)) atTop (𝓝 (-1/2)):=by
  have H:=correction13.add_const 2
  rw [show (-5/2:ℝ)+2=-1/2 by norm_num] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  unfold h0
  field_simp [X.ne'] <;>ring

theorem slope_limit:Tendsto h0 atTop (𝓝 1):=by
  have U:=((angle_ratio_base 3).div (angle_ratio_base 2) one_ne_zero).add
    (tendsto_inv_atTop_zero.const_mul (2:ℝ))
  norm_num at U
  apply U.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (angle_ratio_base 2).eventually (lt_mem_nhds zero_lt_one)] with x X Y
  have P:0<I 0 x:=base_pos X
  have Q:0<I 2 x:=by have Z:0*I 0 x<I 2 x := (lt_div_iff₀ P).mp Y; simpa using Z
  unfold h0
  field_simp [P.ne',Q.ne'] <;>ring

end AdS5CFT4.Perturbative.Pomeron
#print axioms AdS5CFT4.Perturbative.Pomeron.slope_correction
