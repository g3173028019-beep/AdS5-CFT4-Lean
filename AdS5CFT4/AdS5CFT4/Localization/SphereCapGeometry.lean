import AdS5CFT4.Localization.SphereWilsonGeometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Actual induced area of latitude caps in the unit S²
The c=cosθ chart is an ordinary surface chart away from its polar
coordinate singularities. Its genuine Gram determinant equals one.
Consequently the area-integral in the independent Gaussian projected
flux covariance has the original spherical area measure, not guessed
area labels. The one-dimensional cap area endpoints are evaluated
explicitly from this actual chart.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.SphereCapGeometry
open SphereWilsonGeometry
def rad(c:ℝ):ℝ:=sqrt (1-c^2)
def chart(c φ:ℝ):V3:=![rad c*cos φ,rad c*sin φ,c]
def velC(c φ:ℝ):V3:=![-c/rad c*cos φ,-c/rad c*sin φ,1]
def velφ(c φ:ℝ):V3:=![-rad c*sin φ,rad c*cos φ,0]
theorem rad_pos {c:ℝ}(H:c∈Ioo (-1:ℝ) 1):0<rad c:=by
  unfold rad
  apply sqrt_pos.2
  nlinarith [mul_pos (sub_pos.mpr H.2) (show 0<1+c by linarith [H.1])]
theorem rad_sq {c:ℝ}(H:c∈Ioo (-1:ℝ) 1):(rad c)^2=1-c^2:=by
  unfold rad;rw [sq_sqrt]
  nlinarith [mul_pos (sub_pos.mpr H.2) (show 0<1+c by linarith [H.1])]
theorem rad_D {c:ℝ}(H:c∈Ioo (-1:ℝ) 1):HasDerivAt rad (-c/rad c) c:=by
  have P:0<1-c^2:=by rw [←rad_sq H];exact sq_pos_of_pos (rad_pos H)
  apply (((hasDerivAt_pow 2 c).const_sub (1:ℝ)).sqrt P.ne').congr_deriv
  unfold rad;field_simp [(sqrt_pos.2 P).ne'] <;>ring
theorem actual_c {c:ℝ}(H:c∈Ioo (-1:ℝ) 1)(φ:ℝ):
    HasDerivAt (fun c ↦chart c φ) (velC c φ) c:=by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · exact (rad_D H).mul_const (cos φ)
  · exact (rad_D H).mul_const (sin φ)
  · exact hasDerivAt_id _
theorem actual_φ(c φ:ℝ):HasDerivAt (chart c) (velφ c φ) φ:=by
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · apply ((Real.hasDerivAt_cos φ).const_mul (rad c)).congr_deriv
    simp [velφ] <;>ring
  · exact (Real.hasDerivAt_sin φ).const_mul (rad c)
  · exact hasDerivAt_const _ _
theorem c_norm {c:ℝ}(H:c∈Ioo (-1:ℝ) 1)(φ:ℝ):dot (velC c φ) (velC c φ)=1/(1-c^2):=by
  have P:=rad_pos H
  have Q:=rad_sq H
  simp [dot,velC,Fin.sum_univ_succ]
  calc _=c^2/(rad c)^2*((sin φ)^2+(cos φ)^2)+1:=by ring
       _=_:=by rw [sin_sq_add_cos_sq,mul_one,Q];field_simp [show 1-c^2≠0 by rw [←Q];positivity] <;>ring
theorem phi_norm {c:ℝ}(H:c∈Ioo (-1:ℝ) 1)(φ:ℝ):dot (velφ c φ) (velφ c φ)=1-c^2:=by
  simp [dot,velφ,Fin.sum_univ_succ]
  linear_combination (rad c)^2*(sin_sq_add_cos_sq φ)+rad_sq H
theorem orth(c φ:ℝ):dot (velC c φ) (velφ c φ)=0:=by
  simp [dot,velC,velφ,Fin.sum_univ_succ];ring
def areaDensity(c φ:ℝ):ℝ:=
  sqrt (dot (velC c φ) (velC c φ)*dot (velφ c φ) (velφ c φ)-(dot (velC c φ) (velφ c φ))^2)
theorem area_exact {c:ℝ}(H:c∈Ioo (-1:ℝ) 1)(φ:ℝ):areaDensity c φ=1:=by
  have P:1-c^2≠0:=by rw [←rad_sq H];exact pow_ne_zero 2 (rad_pos H).ne'
  unfold areaDensity
  rw [c_norm H,phi_norm H,orth,zero_pow (by decide : 2≠0),sub_zero]
  rw [div_mul_cancel₀ _ P,sqrt_one]
def areaBand(a b:ℝ):ℝ:=∫c in a..b,∫φ in (0:ℝ)..2*π,areaDensity c φ
theorem band {a b:ℝ}(A:-1≤a)(B:b≤1)(H:a≤b):areaBand a b=2*π*(b-a):=by
  unfold areaBand
  rw [intervalIntegral.integral_of_le H,integral_Ioc_eq_integral_Ioo]
  have E:(∫c in Ioo a b,∫φ in (0:ℝ)..2*π,areaDensity c φ)=∫c in Ioo a b,(2*π):=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro c C
    have Z:c∈Ioo (-1:ℝ) 1:=⟨A.trans_lt C.1,C.2.trans_le B⟩
    simp_rw [area_exact Z,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  rw [E,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,←Measure.real,Real.volume_real_Ioo_of_le H]
  ring
theorem north_area(a:ℝ):areaBand (cos a) 1=2*π*(1-cos a):=band (neg_one_le_cos a) le_rfl (cos_le_one a)
theorem south_area(a:ℝ):areaBand (-1) (cos a)=2*π*(1+cos a):=by
  rw [band le_rfl (cos_le_one a) (neg_one_le_cos a)]
  ring
theorem total:areaBand (-1) 1=4*π:=by rw [band le_rfl le_rfl (by norm_num)];ring
#print axioms actual_c
#print axioms actual_φ
#print axioms area_exact
#print axioms band
end AdS5CFT4.Localization.SphereCapGeometry
