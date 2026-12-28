import AdS5CFT4.Localization.Semicircle
import AdS5CFT4.Localization.SphereWilsonPeriod
/-! # Actual squared Cauchy transform of the PW Wigner density
Evaluated on real u>μ>0. This is independent of the supplied bulk
axiodilaton. Reuse genuine positive-circle angular integrals, not a
closed-form resolvent as a definition. A globally continuous clipped
extension equals the exact original denominator throughout the supported
measure. The square of the Cauchy kernel is the quantity appearing
in the one-loop probe coupling, arXiv:1901.02835 Eq. (2.7).
-/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.PilchWarnerResolvent
open SphereWilsonPeriod

def kernel(u m y:ℝ):ℝ:=1/(u-m*y/2)^2
def clipped(u m y:ℝ):ℝ:=1/(max (u-m) (u-m*y/2))^2
def squared(u m:ℝ):ℝ:=semicircle (kernel u m)

theorem continuous_clipped {u m:ℝ}(U:m<u):Continuous (clipped u m):=by
  unfold clipped
  apply continuous_const.div
    ((continuous_const.max (continuous_const.sub ((continuous_id.const_mul m).div_const 2))).pow 2)
  intro y
  exact pow_ne_zero 2 (lt_of_lt_of_le (sub_pos.mpr U) (le_max_left _ _)).ne'

theorem angular {u m:ℝ}(M:0<m)(U:m<u):
    squared u m=(2/π)*∫t in (0:ℝ)..π,sin t^2/(den u m t)^2:=by
  have H:squared u m=semicircle (clipped u m):=by
    unfold squared semicircle
    congr 1
    apply intervalIntegral.integral_congr
    intro y Y
    have Y':y∈Icc (-2:ℝ) 2:=by simpa [uIcc_of_le (by norm_num:(-2:ℝ)≤2)] using Y
    have E:u-m≤u-m*y/2:=by nlinarith only [mul_nonneg M.le (sub_nonneg.mpr Y'.2)]
    simp only [kernel,clipped,max_eq_right E]
  rw [H,semicircle_angular _ (continuous_clipped U)]
  congr 1
  have J:=intervalIntegral.integral_comp_sub_left
    (f:=fun t:ℝ ↦sin t^2/(den u m t)^2) (a:=0) (b:=π) π
  rw [sub_self,sub_zero] at J
  rw [←J]
  apply intervalIntegral.integral_congr
  intro t T
  have E:u-m≤u-m*(-2*cos t)/2:=by
    nlinarith only [mul_nonneg M.le (show 0≤1+cos t by linarith [neg_one_le_cos t])]
  simp only [clipped,max_eq_right E,den,sin_pi_sub,cos_pi_sub]
  ring

theorem both {f:ℝ→ℝ}(h:Continuous f)(E:Function.Even f):
    (∫t in -π..π,f t)=2*∫t in (0:ℝ)..π,f t:=by
  have J:=intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=π)
  change (∫x in (0:ℝ)..π,f (-x))=∫x in -π..0,f x at J
  have EE:(fun x:ℝ ↦f (-x))=f:=funext E
  rw [EE] at J
  rw [←intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (-π) 0) (h.intervalIntegrable 0 π),←J]
  ring

theorem reciprocal_half {u m:ℝ}(M:0<m)(U:m<u):
    (∫t in (0:ℝ)..π,1/(den u m t))=π/sqrt (u^2-m^2):=by
  have P:=sub_pos.mpr U
  have C:Continuous (fun t ↦1/(den u m t)):=continuous_const.div
    (continuous_const.sub (continuous_cos.const_mul m)) (fun t ↦(den_pos P M.le t).ne')
  have E:Function.Even (fun t ↦1/(den u m t)):=by intro t;simp [den,cos_neg]
  have H:=reciprocal P M.le
  rw [both C E,show 2*π/sqrt (u^2-m^2)=2*(π/sqrt (u^2-m^2)) by ring] at H
  linarith only [H]

theorem squared_half {u m:ℝ}(M:0<m)(U:m<u):
    (∫t in (0:ℝ)..π,1/(den u m t)^2)=π*u/((u^2-m^2)*sqrt (u^2-m^2)):=by
  have P:=sub_pos.mpr U
  have Q:0<u+m:=by linarith
  have C:Continuous (fun t ↦1/(den u m t)^2):=continuous_const.div
    ((continuous_const.sub (continuous_cos.const_mul m)).pow 2) (fun t ↦pow_ne_zero 2 (den_pos P M.le t).ne')
  have E:Function.Even (fun t ↦1/(den u m t)^2):=by intro t;simp [den,cos_neg]
  have H:=DiskPairAngular.angular_explicit P Q
  have K:(∫t in -π..π,1/(den u m t)^2)=2*π*u/((u^2-m^2)*sqrt (u^2-m^2)):=by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π≤π),integral_Ioc_eq_integral_Ioo]
    simpa [one_div,den] using H
  rw [both C E,show 2*π*u/((u^2-m^2)*sqrt (u^2-m^2))=2*(π*u/((u^2-m^2)*sqrt (u^2-m^2))) by ring] at K
  linarith only [K]

theorem angular_decompose {u m:ℝ}(M:0<m)(U:m<u)(t:ℝ):
    sin t^2/(den u m t)^2=
      ((m^2-u^2)*(1/(den u m t)^2)+2*u*(1/(den u m t))-1)/m^2:=by
  have P:=den_pos (sub_pos.mpr U) M.le t
  field_simp [M.ne',P.ne']
  unfold den
  linear_combination m^2*(sin_sq_add_cos_sq t)

theorem actual {u m:ℝ}(M:0<m)(U:m<u):
    squared u m=2/m^2*(u/sqrt (u^2-m^2)-1):=by
  have P:=sub_pos.mpr U
  have Q:0<u+m:=by linarith
  have G:0<u^2-m^2:=by nlinarith only [mul_pos P Q]
  have D:Continuous (den u m):=continuous_const.sub (continuous_cos.const_mul m)
  have A:Continuous (fun t ↦1/(den u m t)):=continuous_const.div D (fun t ↦(den_pos P M.le t).ne')
  have B:Continuous (fun t ↦1/(den u m t)^2):=continuous_const.div (D.pow 2) (fun t ↦pow_ne_zero 2 (den_pos P M.le t).ne')
  have I:IntervalIntegrable (fun t ↦(m^2-u^2)*(1/(den u m t)^2)) volume 0 π:=(B.const_mul _).intervalIntegrable _ _
  have J:IntervalIntegrable (fun t ↦2*u*(1/(den u m t))) volume 0 π:=(A.const_mul _).intervalIntegrable _ _
  have K:IntervalIntegrable (fun t ↦(m^2-u^2)*(1/(den u m t)^2)+2*u*(1/(den u m t))) volume 0 π:=I.add J
  rw [angular M U]
  simp_rw [angular_decompose M U]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub K intervalIntegrable_const,
    intervalIntegral.integral_add I J,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,squared_half M U,reciprocal_half M U,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]
  field_simp [M.ne',G.ne',(sqrt_pos.2 G).ne',pi_ne_zero] <;>ring

#print axioms angular
#print axioms actual
end AdS5CFT4.Localization.PilchWarnerResolvent
