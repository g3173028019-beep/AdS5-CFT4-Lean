import AdS5CFT4.SUSY.HooftLineHardLowSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! Actual norm of the selected p=1 hard-mode angular
functions in the canonically normalized field inner product,
with the real sphere area 2 du dφ measured previously.
No complex helicity basis normalization guessed. -/
noncomputable section
open Matrix BigOperators MeasureTheory Real
namespace AdS5CFT4.SUSY.HooftLine
def hardNorm(k a b u φ:ℝ):ℝ:=
 Complex.normSq (scalarSeed k u)+∑i:Fin 3,Complex.normSq (comboV a b u φ i)
theorem actual_hard_norm(k a b:ℝ){u:ℝ}(h:0<u)(v:u<1)(φ:ℝ):
 hardNorm k a b u φ=(k^2+a^2)*(1-u)+b^2*u/2:=by
 have R:sqrt (w u)=sqrt u*lowest u:=by rw [w,Real.sqrt_mul h.le];rfl
 have E:(sqrt u)^2=u:=sq_sqrt h.le
 have F:(lowest u)^2=1-u:=sq_sqrt (sub_pos.mpr v).le
 have T:cos φ^2=1-sin φ^2:=by linarith [Real.sin_sq_add_cos_sq φ]
 unfold hardNorm scalarSeed comboV
 rw [actual_grad_explicit h v]
 simp [gradExplicit,radVector,n,ρ,R,Fin.sum_univ_three,Complex.normSq_apply,
  Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
  Complex.div_re,Complex.div_im,←Complex.ofReal_cos,←Complex.ofReal_sin]
 ring_nf
 all_goals try rw [show (lowest u)^4=((lowest u)^2)^2 by ring]
 all_goals try rw [show (sqrt u)^4=((sqrt u)^2)^2 by ring]
 all_goals try rw [E,F,T]
 all_goals try ring
 all_goals nlinarith [E,F,T]
def sphereNorm(k a b:ℝ):ℝ:=∫u in (0:ℝ)..1,∫φ in (0:ℝ)..(2*π),2*hardNorm k a b u φ
theorem actual_sphere_norm(k a b:ℝ):sphereNorm k a b=2*π*(k^2+a^2+b^2/2):=by
 unfold sphereNorm
 have E:(∫u in (0:ℝ)..1,∫φ in (0:ℝ)..(2*π),2*hardNorm k a b u φ)=
  ∫u in (0:ℝ)..1,(2*π)*(2*((k^2+a^2)*(1-u)+b^2*u/2)):=by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  simp only [actual_hard_norm k a b hu.1 hu.2]
  simp [intervalIntegral.integral_const,smul_eq_mul]
  ring
 rw [E]
 have P:(fun u:ℝ=>2*π*(2*((k^2+a^2)*(1-u)+b^2*u/2)))=
  fun u=>4*π*(k^2+a^2)+((2*π*b^2)-4*π*(k^2+a^2))*u:=by funext u;ring
 have C:Continuous (fun u:ℝ=>((2*π*b^2)-4*π*(k^2+a^2))*u):=by fun_prop
 rw [P,intervalIntegral.integral_add intervalIntegrable_const (C.intervalIntegrable _ _),
  intervalIntegral.integral_const,intervalIntegral.integral_const_mul]
 norm_num [smul_eq_mul,integral_id]
 ring
def scalarSpectralWeight(i:Fin 3):ℝ:=
 sphereNorm 1 0 0/sphereNorm (lowEigen i 0) (lowEigen i 1) (lowEigen i 2)
theorem actual_low_weights(i:Fin 3):
 scalarSpectralWeight i=(![1/4,2/3,1/12]:Fin 3→ℝ) i:=by
 unfold scalarSpectralWeight
 rw [actual_sphere_norm,actual_sphere_norm]
 fin_cases i <;>norm_num [lowEigen] <;>field_simp [Real.pi_ne_zero] <;>ring
#print axioms actual_hard_norm
#print axioms actual_sphere_norm
#print axioms actual_low_weights
end AdS5CFT4.SUSY.HooftLine
