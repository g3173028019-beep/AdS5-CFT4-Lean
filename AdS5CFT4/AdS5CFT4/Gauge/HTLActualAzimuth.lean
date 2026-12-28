import AdS5CFT4.Gauge.HTLAngularResponse
import AdS5CFT4.Gauge.HTLSphere
/-! Explicit φ-average of actual raw 00 and transverse 11 tensor rows.
The true unit-sphere chart has area Gram one, and the independent azimuth
integral supplies exactly one-half, rather than an assigned projection. -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
open Real Complex MeasureTheory Set
open scoped Interval
def az(f:ℝ→ℂ):ℂ:= (∫φ in (0:ℝ)..2*Real.pi,f φ)/(2*(Real.pi:ℂ))
def sphere(f:ℝ→ℝ→ℂ):ℂ:=av (fun u=>az (f u))
theorem az_const(c:ℂ):az (fun _=>c)=c:=by
  unfold az;rw [intervalIntegral.integral_const];simp [Real.pi_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,smul_eq_mul]

theorem az_cos:az (fun φ=>(Real.cos φ:ℂ)^2)=1/2:=by
  unfold az
  simp_rw [←Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal]
  have E:=congrArg (fun r:ℝ=>(r:ℂ)) azimuth_average
  simpa using E

theorem az_scaled_cos(c:ℂ):az (fun φ=>c*(Real.cos φ:ℂ)^2-1)=c/2-1:=by
  unfold az
  have C:Continuous (fun φ=>c*(Real.cos φ:ℂ)^2):=continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_cos).pow 2)
  rw [intervalIntegral.integral_sub (C.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,sub_div,mul_div_assoc]
  change c*az (fun φ=>(Real.cos φ:ℂ)^2)-az (fun _:ℝ=>1)=c/2-1
  rw [az_cos,az_const];ring

theorem true_transverse {ω:ℂ}(p:0<ω.im)(k:ℝ):
    sphere (fun u φ=>raw (wave ω k) (velocity u φ) 1 1)=transAngular ω k:=by
  unfold sphere transAngular av
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  have A:-1≤u ∧ u≤1:=by simpa [uIcc_of_le (by norm_num :(-1:ℝ)≤1)] using hu
  have H:u^2≤1:=by nlinarith [mul_nonneg (show 0≤1-u by linarith [A.2]) (show 0≤1+u by linarith [A.1])]
  simp_rw [actual_transverse ω k u _ (denominator_nonzero p k u) H]
  have E:(fun φ=>(ω^2-(k:ℂ)^2)*((1-u^2:ℝ):ℂ)*(Real.cos φ:ℂ)^2/(denom ω k u)^2-1)=
    (fun φ=>((ω^2-(k:ℂ)^2)*((1-u^2:ℝ):ℂ)/(denom ω k u)^2)*(Real.cos φ:ℂ)^2-1):=by funext φ;ring
  rw [E,az_scaled_cos]
  unfold preTrans;push_cast;ring

theorem true_time {ω:ℂ}(p:0<ω.im)(k:ℝ):
    sphere (fun u φ=>raw (wave ω k) (velocity u φ) 0 0)=timeAngular ω k:=by
  unfold sphere timeAngular
  apply congrArg av
  funext u
  have E:(fun φ=>raw (wave ω k) (velocity u φ) 0 0)=(fun _:ℝ=>
      (ω^2-(k:ℂ)^2)/(denom ω k u)^2-2*ω/denom ω k u+1):=
    funext (fun φ=>actual_time ω k u φ (denominator_nonzero p k u))
  change az (fun φ=>raw (wave ω k) (velocity u φ) 0 0)=raw (wave ω k) (velocity u 0) 0 0
  rw [E,az_const,actual_time ω k u 0 (denominator_nonzero p k u)]
#print axioms true_time
#print axioms true_transverse
end AdS5CFT4.Gauge.HTL
