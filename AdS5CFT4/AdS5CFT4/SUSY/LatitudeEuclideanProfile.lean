import AdS5CFT4.SUSY.LatitudeEuclideanSandwich
import AdS5CFT4.Localization.LatitudeDisk
/-! Both actual regular northern/southern latitude cap profiles
at a chosen positive AdS radial coordinate ρ. Equivalent to the
previous Poincare z=sechρ stable geometry and its first-order
sphere-cap calibration. Independently derive the same normalized
north/south coefficients of the pulled-back spinor projection.
Source: Faraggi–Moreno Eq.B.14; Drukker hep-th/0605151 Eq.3.9. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def capCos(c e R:ℝ):ℝ:=(c*R+e)/(R+e*c)
def capSin(c s e r R:ℝ):ℝ:=s*r/(R+e*c)
def capSlope(c s e R:ℝ):ℝ:=e*s/(R+e*c)
lemma cap_denom(c e R:ℝ)(hc:|c|≤1)(he:e^2=1)(hR:1<R):0<R+e*c:=by
 have H:|e|=1:=by rw [←Real.sqrt_sq_eq_abs,he,Real.sqrt_one]
 have E:|e*c|≤1:=by rw [abs_mul,H,one_mul];exact hc
 have F:=abs_le.mp E
 linarith
lemma cap_unit(c s e r R:ℝ)(h0:c^2+s^2=1)(he:e^2=1)(hR:R^2-r^2=1)(hn:R+e*c≠0):
 capCos c e R^2+capSin c s e r R^2=1:=by
 unfold capCos capSin
 rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero _ hn),one_mul]
 linear_combination (R^2-1)*h0 + (s^2)*(-hR) + (1-c^2)*he
lemma capCos_diff(c s e R:ℝ)(h0:c^2+s^2=1)(hn:R+e*c≠0):
 capCos c e R-c=e*s^2/(R+e*c):=by
 unfold capCos
 apply (eq_div_iff hn).2
 rw [sub_mul,div_mul_cancel₀ _ hn]
 linear_combination -e*h0
lemma capSlope_relation(c s e r R:ℝ)(hr:r≠0):
 capSlope c s e R=e*capSin c s e r R/r:=by
 unfold capSlope capSin;field_simp [hr]
lemma cap_norm(r s e:ℝ)(hr:0<r)(he:e^2=1):
 eNorm r s (e*s/r)=(r^2+s^2)/r:=by
 rw [eNorm,eDet,←Real.sqrt_sq (show 0≤(r^2+s^2)/r from by positivity)]
 congr 1
 rw [div_pow,mul_pow,he,one_mul,div_pow]
 have E:1+s^2/r^2=(r^2+s^2)/r^2:=by field_simp [hr.ne']
 rw [E,pow_two (r^2+s^2)]
 ring

theorem cap_coefficients(c s e r R:ℝ)(h0:c^2+s^2=1)(he:e^2=1)
 (hr:0<r)(hn:R+e*c≠0):
 let t:=capSin c s e r R
 let w:=capCos c e R
 let d:=capSlope c s e R
 (r*w-d*t*R)=c*eNorm r t d ∧ (d*r*w+t*R)=s*eNorm r t d:=by
 dsimp only
 rw [capSlope_relation _ _ _ _ _ hr.ne',cap_norm _ _ _ hr he]
 let t:=capSin c s e r R
 let w:=capCos c e R
 have E:w-c=e*s^2/(R+e*c):=capCos_diff c s e R h0 hn
 have F:c+e*R=e*(R+e*c):=by linear_combination -c*he
 have G:e*w+R=(R+e*c)+s^2/(R+e*c):=by
  have J:=congrArg (fun x:ℝ=>e*x) E
  rw [mul_sub,mul_div_assoc,←mul_assoc,←pow_two,he,one_mul] at J
  linarith
 change r*w-e*t/r*t*R=c*((r^2+t^2)/r) ∧ (e*t/r*r*w+t*R)=s*((r^2+t^2)/r)
 constructor
 ·
   -- compare numerator terms via w-c and c+eR
   have J:r^2*(w-c)=t^2*(c+e*R):=by
    rw [E,F];dsimp [t,capSin]
    field_simp [hn] <;>ring
   apply (mul_right_cancel₀ hr.ne')
   rw [sub_mul,show (e*t/r*t*R)*r=e*t^2*R by field_simp [hr.ne'] <;>ring, mul_assoc c,div_mul_cancel₀ _ hr.ne']
   linear_combination J
 · have J:r*t*(e*w+R)=s*(r^2+t^2):=by
    rw [G];dsimp [t,capSin]
    field_simp [hn] <;>ring
   apply (mul_right_cancel₀ hr.ne')
   rw [div_mul_cancel₀ _ hr.ne',mul_assoc s,div_mul_cancel₀ _ hr.ne']
   linear_combination J

lemma regular_profile(c s e ρ:ℝ)(h0:c^2+s^2=1)(hc:|c|≤1)(he:e^2=1)(hρ:0<ρ):
 let r:=Real.sinh ρ
 let R:=Real.cosh ρ
 0<R+e*c ∧ 0<r ∧ capCos c e R^2+capSin c s e r R^2=1:=by
 have hr:0<Real.sinh ρ:=Real.sinh_pos_iff.2 hρ
 have hR:1<Real.cosh ρ:=by nlinarith [Real.cosh_sq_sub_sinh_sq ρ,Real.one_le_cosh ρ,sq_pos_of_pos hr]
 have hn:=cap_denom c e _ hc he hR
 exact ⟨hn,hr,cap_unit c s e _ _ h0 he (Real.cosh_sq_sub_sinh_sq ρ) hn.ne'⟩

lemma cap_cos_derivative(c s e ρ:ℝ)(h0:c^2+s^2=1)(hn:Real.cosh ρ+e*c≠0):
 HasDerivAt (fun x=>capCos c e (Real.cosh x))
   (-(capSin c s e (Real.sinh ρ) (Real.cosh ρ))*capSlope c s e (Real.cosh ρ)) ρ:=by
 have E:=((((Real.hasDerivAt_cosh ρ).const_mul c).add_const e).div
   ((Real.hasDerivAt_cosh ρ).add_const (e*c)) hn)
 apply E.congr_deriv
 unfold capSin capSlope
 calc
  _=(-(e*s^2*Real.sinh ρ))/(Real.cosh ρ+e*c)^2:=by
    congr 1
    linear_combination e*Real.sinh ρ*h0
  _=_:=by field_simp [hn] <;>ring
lemma profile_old_disk(c ρ:ℝ)(h:Real.cosh ρ+c≠0):
 capCos c 1 (Real.cosh ρ)=AdS5CFT4.Localization.LatitudeDisk.q c (1/Real.cosh ρ):=by
 unfold capCos AdS5CFT4.Localization.LatitudeDisk.q
 have H:(Real.cosh ρ)≠0:=(Real.cosh_pos ρ).ne'
 field_simp [H,h] <;>ring
#print axioms cap_coefficients
#print axioms regular_profile
#print axioms cap_cos_derivative
#print axioms profile_old_disk
end AdS5CFT4.SUSY.IIBSpin.Latitude
