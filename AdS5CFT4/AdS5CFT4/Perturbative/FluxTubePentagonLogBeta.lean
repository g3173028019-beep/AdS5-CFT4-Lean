import AdS5CFT4.SUSY.BetaContourProfile
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual two-square tree profile for one propagating scalar. The
positive logarithmic coordinates of its Fourier integral yield a
genuine two-variable Euler density. Evaluate with a real translation
and two independently verified complex beta integrals, proving
joint absolute convergence on the interior strip. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Heptagon
open Real MeasureTheory Filter Set
open AdS5CFT4.SUSY.BetaContour

def l(x:ℝ):ℝ:=log (1+exp x)
def d(a b:ℂ)(x y:ℝ):ℂ:=
  Complex.exp ((x:ℂ)*a+(y:ℂ)*b-(log (1+exp x+exp y):ℂ))

theorem log_profile(a b:ℂ)(x:ℝ):
    L a b x=Complex.exp ((x:ℂ)*a-(l x:ℂ)*(a+b)):=by
  have E:Real.sigmoid x=exp x/(1+exp x):=by
    rw [Real.sigmoid_def,exp_neg]
    field_simp [(exp_pos _).ne',show 1+exp x≠0 by positivity]
    <;>ring
  have F:1-Real.sigmoid x=1/(1+exp x):=by
    rw [E];field_simp [show 1+exp x≠0 by positivity];ring
  unfold L X Y l
  rw [F,E,log_div (exp_pos _).ne' (by positivity),log_div one_ne_zero (by positivity),log_exp,log_one]
  congr 1;push_cast;ring

theorem log_shift(x y:ℝ):l (x-l y)+l y=log (1+exp x+exp y):=by
  unfold l
  rw [←log_mul (by positivity) (by positivity),exp_sub,exp_log (by positivity)]
  congr 1
  field_simp [show 1+exp y≠0 by positivity];ring

theorem actual_factor(a b:ℂ)(x y:ℝ):
    d a b x y=L a (1-a) (x-l y)*L b (1-a-b) y:=by
  rw [log_profile,log_profile,←Complex.exp_add]
  unfold d
  congr 1;push_cast
  have H:((l (x-l y):ℝ):ℂ)+(l y:ℂ)=(log (1+exp x+exp y):ℂ):=by
    rw [←Complex.ofReal_add,log_shift]
  linear_combination H

theorem beta_L1 {a b:ℂ}(A:0<a.re)(B:0<b.re):Integrable (L a b):=by
  have M:Measurable (L a b):=by
    rw [show L a b=fun x:ℝ=>Complex.exp ((x:ℂ)*a-(l x:ℂ)*(a+b)) by exact funext (log_profile a b)]
    unfold l;fun_prop
  apply (ip A B).norm.mono' M.aestronglyMeasurable
  filter_upwards with x
  unfold profile
  simp_rw [log_profile,Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring_nf
  simp

theorem actual_abs {a b:ℂ}(A:0<a.re)(B:0<b.re)(C:0<(1-a-b).re):
    Integrable (fun z:ℝ×ℝ=>d a b z.1 z.2) (volume.prod volume):=by
  have D:0<(1-a).re:=by simp only [Complex.sub_re,Complex.one_re] at *;linarith
  have I:=beta_L1 A D
  have J:=beta_L1 B C
  have M:Measurable (fun z:ℝ×ℝ=>d a b z.1 z.2):=by unfold d;fun_prop
  apply (integrable_prod_iff' M.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with y
    have K:Integrable (fun x:ℝ=>L a (1-a) (x-l y)):=I.comp_sub_right (l y)
    apply (K.mul_const (L b (1-a-b) y)).congr
    filter_upwards with x
    exact (actual_factor a b x y).symm
  · apply (J.norm.const_mul (∫x:ℝ,‖L a (1-a) x‖)).congr
    filter_upwards with y
    simp_rw [actual_factor,norm_mul]
    rw [integral_mul_const,integral_sub_right_eq_self (fun x:ℝ=>‖L a (1-a) x‖) (l y)]

theorem actual_log_beta {a b:ℂ}(A:0<a.re)(B:0<b.re)(C:0<(1-a-b).re):
    (∫y:ℝ,∫x:ℝ,d a b x y)=
      Complex.Gamma a*Complex.Gamma b*Complex.Gamma (1-a-b):=by
  have D:0<(1-a).re:=by simp only [Complex.sub_re,Complex.one_re] at *;linarith
  simp_rw [actual_factor,integral_mul_const,integral_sub_right_eq_self]
  rw [integral_const_mul,euler A D,euler B C]
  unfold ratio
  have E:(a+(1-a):ℂ)=1:=by ring
  have F:(b+(1-a-b):ℂ)=1-a:=by ring
  rw [E,F,Complex.Gamma_one,div_one]
  field_simp [Complex.Gamma_ne_zero_of_re_pos D]
  <;>ring

#print axioms actual_abs
#print axioms actual_log_beta
end AdS5CFT4.Perturbative.FluxTube.Heptagon
