import Mathlib
/-! Correa--Henn--Maldacena--Sever arXiv:1202.4455v2 §3,
(34)-(37): exact S² cylinder chart for the DGRT wedge.
The actual sphere embedding and genuine coordinate derivatives
give an induced diagonal metric sech²τ (dτ²+dψ²).
-/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.NearBPSCusp
def h(t:ℝ):ℝ:=(cosh t)⁻¹
def k(t:ℝ):ℝ:=tanh t
lemma h_pos(t:ℝ):0<h t:=inv_pos.2 (cosh_pos t)
lemma sphere_identity(t:ℝ):h t^2+k t^2=1:=by
  unfold h k
  rw [tanh_eq_sinh_div_cosh]
  have H:=Real.cosh_sq_sub_sinh_sq t
  field_simp [(cosh_pos t).ne']
  nlinarith
lemma h_jet(t:ℝ):HasDerivAt h (-h t*k t) t:=by
  unfold h k
  rw [tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_cosh t).inv (cosh_pos t).ne' using 1
  field_simp [(cosh_pos t).ne']
lemma k_jet(t:ℝ):HasDerivAt k (h t^2) t:=by
  unfold k h
  simp_rw [tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (cosh_pos t).ne' using 1
  have E:=Real.cosh_sq_sub_sinh_sq t
  field_simp [(cosh_pos t).ne']
  nlinarith
abbrev Vec:=Fin 3→ℝ
def dot(a b:Vec):ℝ:=∑i,a i*b i
def cross(a b:Vec):Vec:=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def point(t ψ:ℝ):Vec:=![k t,h t*cos ψ,h t*sin ψ]
def timeTangent(t ψ:ℝ):Vec:=![h t^2,-h t*k t*cos ψ,-h t*k t*sin ψ]
def angleTangent(t ψ:ℝ):Vec:=![0,-h t*sin ψ,h t*cos ψ]
theorem actual_time(t ψ:ℝ)(i:Fin 3):
    HasDerivAt (fun t↦point t ψ i) (timeTangent t ψ i) t:=by
  fin_cases i
  · simpa [point,timeTangent] using k_jet t
  · simpa [point,timeTangent] using (h_jet t).mul_const (cos ψ)
  · simpa [point,timeTangent] using (h_jet t).mul_const (sin ψ)
theorem actual_angle(t ψ:ℝ)(i:Fin 3):
    HasDerivAt (fun ψ↦point t ψ i) (angleTangent t ψ i) ψ:=by
  fin_cases i
  · simpa [point,angleTangent] using (hasDerivAt_const ψ (k t))
  · simpa [point,angleTangent,mul_neg,neg_mul] using (hasDerivAt_cos ψ).const_mul (h t)
  · simpa [point,angleTangent] using (hasDerivAt_sin ψ).const_mul (h t)
theorem point_unit(t ψ:ℝ):dot (point t ψ) (point t ψ)=1:=by
  simp [dot,Fin.sum_univ_three,point]
  have A:=sphere_identity t
  have B:=Real.sin_sq_add_cos_sq ψ
  linear_combination A+h t^2*B
theorem time_norm(t ψ:ℝ):
    dot (timeTangent t ψ) (timeTangent t ψ)=h t^2:=by
  simp [dot,Fin.sum_univ_three,timeTangent]
  have A:=sphere_identity t
  have B:=Real.sin_sq_add_cos_sq ψ
  linear_combination h t^2*A+h t^2*k t^2*B
theorem angle_norm(t ψ:ℝ):
    dot (angleTangent t ψ) (angleTangent t ψ)=h t^2:=by
  simp [dot,Fin.sum_univ_three,angleTangent]
  linear_combination h t^2*Real.sin_sq_add_cos_sq ψ
theorem cross_term(t ψ:ℝ):dot (timeTangent t ψ) (angleTangent t ψ)=0:=by
  simp [dot,Fin.sum_univ_three,timeTangent,angleTangent];ring
def areaDensity(t ψ:ℝ):ℝ:=
  sqrt (dot (timeTangent t ψ) (timeTangent t ψ)*dot (angleTangent t ψ) (angleTangent t ψ)-
   dot (timeTangent t ψ) (angleTangent t ψ)^2)
theorem actual_area(t ψ:ℝ):areaDensity t ψ=h t^2:=by
  unfold areaDensity
  rw [time_norm,angle_norm,cross_term,pow_two (0:ℝ),zero_mul,sub_zero,←pow_two]
  exact Real.sqrt_sq (sq_nonneg _)
#print axioms actual_time
#print axioms actual_angle
#print axioms actual_area
end AdS5CFT4.Localization.NearBPSCusp
