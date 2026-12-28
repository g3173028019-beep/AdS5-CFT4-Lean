import AdS5CFT4.Localization.LatitudeCylinderAngular
/-! # Actual real scaled angular integrals, with no formal saddle
The two endpoints of the unit circle give the same real half-circle
integral. Scaling precisely by 2πw for u=w² converts the original
Fourier coefficient to an integral on (0,πw] with its physical
normalization retained. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace AdS5CFT4.Localization.LatitudeCylinder
open SchurGas Annular
theorem wave_cos(x:ℝ):wave x=(2*cos (2*π*x):ℝ):=by
  unfold wave char
  have E:((1:ℤ):ℂ)*(2*(π:ℂ)*Complex.I)*(x:ℂ)=(2*(π:ℂ)*(x:ℂ))*Complex.I:=by norm_num;ring
  have F:(((-1:ℤ):ℂ)*(2*(π:ℂ)*Complex.I)*(x:ℂ))=(-(2*(π:ℂ)*(x:ℂ)))*Complex.I:=by norm_num;ring
  rw [E,F,←Complex.two_cos]
  push_cast;norm_num
theorem character_real(d:ℕ)(x:ℝ):(char (-(d:ℤ)) x).re=cos ((d:ℝ)*2*π*x):=by
  unfold char
  have E:((-(d:ℤ):ℤ):ℂ)*(2*(π:ℂ)*Complex.I)*(x:ℂ)=((-((d:ℝ)*2*π*x)):ℝ)*Complex.I:=by push_cast;ring
  rw [E,Complex.exp_ofReal_mul_I_re,cos_neg]
def cosWeight(u:ℝ)(d:ℕ)(x:ℝ):ℝ:=exp (2*u*cos (2*π*x))*cos ((d:ℝ)*2*π*x)
@[fun_prop] theorem cos_weight_cont(u:ℝ)(d:ℕ):Continuous (cosWeight u d):=by unfold cosWeight;fun_prop
theorem bessel_real{u:ℝ}(U:0≤u)(d:ℕ):besselI u d=∫x,cosWeight u d x ∂circle:=by
  have H:=actual_fourier U d
  have M:Continuous (fun x↦Complex.exp ((u:ℂ)*wave x)*char (-(d:ℤ)) x):=by fun_prop
  have J:Integrable (fun x↦Complex.exp ((u:ℂ)*wave x)*char (-(d:ℤ)) x) circle:=by
    apply Integrable.mono' (integrable_const (exp (2*u))) M.aestronglyMeasurable
    exact Eventually.of_forall (fun x↦by
      rw [norm_mul,char_norm,mul_one,wave_cos,←Complex.ofReal_mul,←Complex.ofReal_exp,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (2*π*x)) (show 0≤2*u by positivity)])
  have R:=integral_re J
  rw [H] at R
  simp only [RCLike.re_eq_complex_re,Complex.ofReal_re] at R
  have E(x:ℝ):(Complex.exp ((u:ℂ)*wave x)*char (-(d:ℤ)) x).re=cosWeight u d x:=by
    rw [wave_cos,←Complex.ofReal_mul,←Complex.ofReal_exp,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,character_real]
    unfold cosWeight;ring
  simp_rw [E] at R
  exact R.symm
theorem cos_reflection(u:ℝ)(d:ℕ)(x:ℝ):cosWeight u d (1-x)=cosWeight u d x:=by
  unfold cosWeight
  have H:cos (2*π*(1-x))=cos (2*π*x):=by
    convert cos_nat_mul_two_pi_sub (2*π*x) 1 using 2 <;> push_cast <;> ring
  rw [H,show (d:ℝ)*2*π*(1-x)=(d:ℝ)*(2*π)-(d:ℝ)*2*π*x by ring,cos_nat_mul_two_pi_sub]
theorem bessel_half{u:ℝ}(U:0≤u)(d:ℕ):besselI u d=2*∫x in (0:ℝ)..(1/2),cosWeight u d x:=by
  rw [bessel_real U d]
  unfold circle
  rw [←intervalIntegral.integral_of_le zero_le_one,
    ←intervalIntegral.integral_add_adjacent_intervals ((cos_weight_cont u d).intervalIntegrable 0 (1/2))
      ((cos_weight_cont u d).intervalIntegrable (1/2) 1)]
  have H:=intervalIntegral.integral_comp_sub_left (f:=cosWeight u d) (a:=0) (b:=1/2) 1
  simp_rw [cos_reflection] at H
  norm_num at H
  rw [←H];ring
def saddle(w:ℝ)(d:ℕ)(t:ℝ):ℝ:=exp (2*w^2*(cos (t/w)-1))*cos ((d:ℝ)*t/w)
@[fun_prop] theorem saddle_cont(w:ℝ)(d:ℕ):Continuous (saddle w d):=by unfold saddle;fun_prop
def scaled(w:ℝ)(d:ℕ):ℝ:=w*exp (-2*w^2)*besselI (w^2) d
theorem scale_exact{w:ℝ}(W:0<w)(d:ℕ):
    scaled w d=(1/π)*∫t in (0:ℝ)..(π*w),saddle w d t:=by
  unfold scaled
  rw [bessel_half (sq_nonneg _) d]
  have H:=intervalIntegral.integral_comp_mul_right (f:=saddle w d) (a:=0) (b:=1/2)
    (c:=2*π*w) (by positivity : (2*π*w:ℝ)≠0)
  simp only [zero_mul,smul_eq_mul] at H
  rw [show (1/2:ℝ)*(2*π*w)=π*w by ring] at H
  have E(x:ℝ):saddle w d (x*(2*π*w))=exp (-2*w^2)*cosWeight (w^2) d x:=by
    unfold saddle cosWeight
    rw [show x*(2*π*w)/w=2*π*x by field_simp <;> ring]
    rw [show (d:ℝ)*(x*(2*π*w))/w=(d:ℝ)*2*π*x by field_simp <;> ring]
    rw [←mul_assoc,←exp_add]
    congr 2;ring
  simp_rw [E,intervalIntegral.integral_const_mul] at H
  rw [show 1/π*(∫t in (0:ℝ)..(π*w),saddle w d t)=
      (2*w)*((2*π*w)⁻¹*(∫t in (0:ℝ)..(π*w),saddle w d t)) by field_simp]
  rw [←H];ring
#print axioms bessel_real
#print axioms bessel_half
#print axioms scale_exact
end AdS5CFT4.Localization.LatitudeCylinder
