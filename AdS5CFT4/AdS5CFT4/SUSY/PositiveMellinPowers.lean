import AdS5CFT4.SUSY.BetaContourProfile

/-! # Positive-base Mellin powers and the Beta-prime Schwinger kernel
Only the real logarithm at positive parameter bases is needed even for
complex vertical exponents. All identities below are on that support. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.Schwinger
open BetaContour

def powc (x:ℝ)(a:ℂ):=Complex.exp ((Real.log x:ℂ)*a)

theorem same {x:ℝ}(p:0<x)(a:ℂ):powc x a=(x:ℂ)^a:=by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr p.ne'),←Complex.ofReal_log p.le];rfl
theorem pc_norm (x:ℝ)(a:ℂ)(p:0<x):‖powc x a‖=x^a.re:=by
  unfold powc;rw [Complex.norm_exp,Real.rpow_def_of_pos p];simp [Complex.mul_re]
theorem pc_add (x:ℝ)(a b:ℂ):powc x (a+b)=powc x a*powc x b:=by
  unfold powc;rw [mul_add,Complex.exp_add]
theorem pc_one {x:ℝ}(p:0<x):powc x 1=x:=by rw [same p,Complex.cpow_one]
theorem pc_mul {x y:ℝ}(p:0<x)(q:0<y)(a:ℂ):powc (x*y) a=powc x a*powc y a := by
  unfold powc;rw [log_mul p.ne' q.ne'];push_cast;rw [add_mul,Complex.exp_add]
theorem pc_div {x y:ℝ}(p:0<x)(q:0<y)(a:ℂ):powc (x/y) a=powc x a*powc y (-a):=by
  unfold powc;rw [log_div p.ne' q.ne'];push_cast;rw [←Complex.exp_add];congr 1;ring
theorem pc_real {x:ℝ}(p:0<x)(a:ℝ):powc x a=((x^a:ℝ):ℂ):=by
  unfold powc;rw [Real.rpow_def_of_pos p,Complex.ofReal_exp];push_cast;rfl

theorem euler_gamma {a:ℂ}(ha:0<a.re){r:ℝ}(hr:0<r):
    ∫t in Ioi (0:ℝ),powc t (a-1)*(exp (-(r*t)):ℂ)=powc r (-a)*Complex.Gamma a:=by
  have H:=Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
  have D:=pc_div zero_lt_one hr a
  have J:powc 1 a=1:=by simp [powc]
  rw [J,one_mul,same (one_div_pos.mpr hr)] at D
  push_cast at D
  rw [←D,←H]
  apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
  dsimp only;rw [same ht,Complex.ofReal_exp];push_cast;rfl

def betaP (a b:ℂ)(x:ℝ):=powc x (a-1)*powc (1+x) (-(a+b))

theorem beta_prime {a b:ℂ}(ha:0<a.re)(hb:0<b.re):
    ∫x in Ioi (0:ℝ),betaP a b x=ratio a b:=by
  have T:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _↦(Real.hasDerivAt_exp x).hasDerivWithinAt) (Real.exp_strictMono.monotone.monotoneOn Set.univ) (betaP a b)
  rw [Set.image_univ,range_exp,setIntegral_univ] at T
  rw [T,←euler ha hb]
  apply integral_congr_ae;filter_upwards with x
  have E:0<exp x:=exp_pos _
  have C:0<1+exp x:=by positivity
  have y:sigmoid x=exp x/(1+exp x):=by rw [sigmoid_def,exp_neg];field_simp [E.ne',C.ne'];ring
  have w:1-sigmoid x=1/(1+exp x):=by rw [y];field_simp [C.ne'];ring
  unfold betaP L X Y;rw [w,y,log_div E.ne' C.ne',log_div one_ne_zero C.ne',log_one,log_exp,
    Complex.real_smul]
  unfold powc;rw [log_exp,Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  congr 1;push_cast;ring

#print axioms beta_prime
end AdS5CFT4.SUSY.Schwinger
