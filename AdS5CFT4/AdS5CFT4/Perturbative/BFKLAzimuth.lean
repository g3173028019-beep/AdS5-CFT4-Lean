import AdS5CFT4.Moduli.LLMAngularIntegral
import AdS5CFT4.Moduli.LLMDiskPolar

/-! # Real–virtual cancellation in the light-ray color-dipole kernel

Linearized leading-log Wilson dipole (Balitsky–Chirilli 0903.5326),
forward channel, parent endpoints 0,1 in the transverse complex plane.
Instead of separating divergent real and virtual integrals, assign the
linear weights Re z and 1−Re z to the two virtual counterterms. Each
child then vanishes at its own collinear pole before integrating. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Filter MeasureTheory Set AdS5CFT4.Moduli.LLM
open scoped Interval
set_option linter.unusedSimpArgs false

def state (F:ℝ→ℝ) (z:ℂ):=‖z‖*F (log ‖z‖)
def dipole (F:ℝ→ℝ) (z:ℂ):=(state F z+state F (1-z)-state F 1)/(‖z‖^2*‖1-z‖^2)
def child (F:ℝ→ℝ) (z:ℂ):=(state F z-z.re*F 0)/(‖z‖^2*‖1-z‖^2)
theorem divide_virtual (F:ℝ→ℝ) (z:ℂ):dipole F z=child F z+child F (1-z):=by
  simp only [dipole,child,sub_sub_cancel,Complex.sub_re,Complex.one_re]
  simp only [state,norm_one,log_one,one_mul];ring

def chord (r θ:ℝ):=1+r^2-2*r*cos θ
def unitAz (r θ:ℝ):=(chord r θ)⁻¹
def cancelAz (r θ:ℝ):=(1-cos θ)/(chord r θ)
theorem chord_positive {r:ℝ} (R:0<r) (N:r≠1) (θ:ℝ):0<chord r θ:=by
  unfold chord;nlinarith [mul_nonneg R.le (sub_nonneg.mpr (cos_le_one θ)),sq_pos_of_ne_zero (sub_ne_zero.mpr N)]
theorem az_positive {r:ℝ} (R:0<r) (N:r≠1) (θ:ℝ):0≤unitAz r θ ∧ 0≤cancelAz r θ:=
  ⟨inv_nonneg.mpr (chord_positive R N _).le,div_nonneg (sub_nonneg.mpr (cos_le_one _)) (chord_positive R N _).le⟩
theorem az_cont {r:ℝ} (R:0<r) (N:r≠1):Continuous (unitAz r) ∧ Continuous (cancelAz r):=by
  have C:Continuous (chord r):=by unfold chord;fun_prop
  exact ⟨C.inv₀ (fun t=>(chord_positive R N t).ne'),(continuous_const.sub continuous_cos).div C (fun t=>(chord_positive R N t).ne')⟩

theorem cart_chord (r θ:ℝ): ‖1-polarPoint r θ‖^2=chord r θ:=by
  rw [Complex.sq_norm,Complex.normSq_apply];simp [polarPoint,chord,Complex.mul_re,Complex.mul_im];simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.ofReal_re]
  linear_combination r^2*(sin_sq_add_cos_sq θ)
theorem polar_r {r:ℝ} (R:0<r) (θ:ℝ):‖polarPoint r θ‖=r:=by
  have E:‖polarPoint r θ‖^2=r^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply];simp [polarPoint,Complex.mul_re,Complex.mul_im];simp only [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.ofReal_re]
    linear_combination r^2*(sin_sq_add_cos_sq θ)
  exact (sq_eq_sq₀ (norm_nonneg _) R.le).mp E

theorem physical_angle (F:ℝ→ℝ) {r:ℝ} (R:0<r) (θ:ℝ):
    r*child F (polarPoint r θ)=F 0*cancelAz r θ+(F (log r)-F 0)*unitAz r θ:=by
  unfold child state unitAz cancelAz;rw [polar_r R,cart_chord]
  simp only [polarPoint,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_add,sub_zero,zero_mul]
  by_cases D:chord r θ=0 <;> field_simp [R.ne',D] <;>ring

def radialA (r:ℝ):=2*π/|1-r^2|
def radialC (r:ℝ):=if r<1 then 2*π/(1+r) else 2*π/(r*(1+r))

theorem full_azimuth {r:ℝ} (R:0<r) (N:r≠1):
    (∫θ in (0:ℝ)..2*π,unitAz r θ)=radialA r ∧ (∫θ in (0:ℝ)..2*π,cancelAz r θ)=radialC r:=by
  have M:2*r<1+r^2:=by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr N)]
  have B:1-r^2≠0:=by intro U;apply N;nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr N),mul_pos R (show 0<1 by norm_num)]
  have Z:=inv_angular (show 0≤2*r by positivity) M (abs_pos.mpr B) (show |1-r^2|^2=(1+r^2)^2-(2*r)^2 by rw [sq_abs];ring)
  change (∫θ in 0..2*π,unitAz r θ)=radialA r at Z
  refine ⟨Z,?_⟩
  have J (θ:ℝ): cancelAz r θ=1/(2*r)-((1-r)^2/(2*r))*unitAz r θ:=by
    unfold cancelAz unitAz;field_simp [R.ne',(chord_positive R N θ).ne'];unfold chord;ring
  simp_rw [J];rw [intervalIntegral.integral_sub intervalIntegrable_const
    (((az_cont R N).1.const_mul _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    Z,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul];unfold radialA radialC
  split_ifs with H
  · rw [abs_of_pos (by nlinarith [sq_lt_sq' (show -1<r by linarith) H] : 0<1-r^2)]
    field_simp [R.ne',B,show 1+r≠0 by positivity];ring
  · rw [abs_of_neg (show 1-r^2<0 by have T:1<r:=lt_of_le_of_ne (le_of_not_gt H) N.symm;nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr N)])]
    field_simp [R.ne',B,show 1+r≠0 by positivity];ring

theorem sphere_slice (F:ℝ→ℝ) {r:ℝ} (R:0<r) (N:r≠1):
    (∫θ in (0:ℝ)..2*π,r*child F (polarPoint r θ))=F 0*radialC r+(F (log r)-F 0)*radialA r:=by
  simp_rw [physical_angle F R]
  obtain ⟨C,D⟩:=az_cont R N
  rw [intervalIntegral.integral_add ((D.const_mul _).intervalIntegrable _ _) ((C.const_mul _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,(full_azimuth R N).1,(full_azimuth R N).2]

end AdS5CFT4.Perturbative.Regge
#print axioms AdS5CFT4.Perturbative.Regge.sphere_slice
