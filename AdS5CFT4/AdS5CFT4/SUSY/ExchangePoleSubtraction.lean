import AdS5CFT4.SUSY.ExchangeLogInterval

/-! # Separating a genuine O(U) term from the first inverse exchange contour
Both parts of the subtraction have ordinary convergent integrals. The
leading protected row is the Euler beta integral B(z−1,1); the rest is
the previous controlled log interval. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ExchangeLC
open Schwinger Lightcone StrongIntegrated BetaContour

def lead (z:ℂ)(s:ℝ):=(exp (-s):ℂ)*oneEnd z s
theorem lead_beta (z:ℂ)(t:ℝ):lead z t=L (z-1) 1 t:=by
  unfold lead oneEnd powc L;rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;push_cast
  have H:((X t:ℂ)-(Y t:ℂ))=t:=by exact_mod_cast logit t
  change -(t:ℂ)+(X t:ℂ)*z=(X t:ℂ)*(z-1)+(Y t:ℂ)*1;linear_combination H

theorem protected_mass {z:ℂ}(Z:1<z.re):∫s,lead z s=1/(z-1):=by
  simp_rw [lead_beta]
  have p:0<(z-1).re:=by simp;linarith
  have nz:z-1≠0:=fun eq↦by simp [eq] at p
  rw [euler p (by norm_num),ratio,Complex.Gamma_one,mul_one,Complex.Gamma_add_one _ nz]
  field_simp [nz,Complex.Gamma_ne_zero_of_re_pos p]

theorem protected_int {z:ℂ}(Z:1<z.re):Integrable (lead z):=by
  apply Integrable.of_integral_ne_zero;rw [protected_mass Z];apply one_div_ne_zero
  have h:0<(z-1).re:=by simp;linarith
  exact fun e↦by simp [e] at h

theorem left_shift (A B:ℂ)(t:ℝ):
    L (A-1) (B-1) t=((exp t:ℂ)+2+(exp (-t):ℂ))*L A B t:=by
  have l:L (A-1) (B-1) t*L 1 1 t=L A B t:=by unfold L;rw [←Complex.exp_add];congr 1;ring
  have e:L 1 1 t=(sigmoid t:ℂ)*(sigmoid (-t):ℂ):=by
    unfold L X Y;rw [mul_one,mul_one,Complex.exp_add,←Complex.ofReal_exp,←Complex.ofReal_exp,
      exp_log (sigmoid_pos _),exp_log (sub_pos.mpr (sigmoid_lt_one _)),sigmoid_neg]
  have prod: (exp t+2+exp (-t))*(sigmoid t*sigmoid (-t))=1:=by
    simp only [sigmoid_def,neg_neg,exp_neg t];field_simp [(exp_pos t).ne',
      (by positivity:1+exp t≠0),(by positivity:1+(exp t)⁻¹≠0)] <;>ring
  have c:((exp t:ℂ)+2+(exp (-t):ℂ))*L 1 1 t=1:=by rw [e];exact_mod_cast prod
  rw [←l];linear_combination -(L (A-1) (B-1) t)*c

theorem exact_sub (q:ℂ)(R t:ℝ):(exp (-R*p₀):ℂ)*
    (L (((p₀:ℂ)+q)-1) ((b₀:ℂ)-1) t*L b₀ ((p₀:ℂ)+q) (t+-R))=
    (exp (-2*R):ℂ)*((exp R:ℂ)*lead (2+q) (R-t)+density (2+q) R t):=by
  rw [left_shift]
  have G:=gluelog 0 q R t
  simp only [Nat.cast_zero,add_zero,damp,pow_zero,mul_one,Lightcone.shape,pc_mul (sigmoid_pos t) (sigmoid_pos (R-t))] at G
  change (exp (-R*p₀):ℂ)*(L ((p₀:ℂ)+q) b₀ t*L b₀ ((p₀:ℂ)+q) (t+-R))=
       (exp (-2*R):ℂ)*(oneEnd (2+q) t*oneEnd (2+q) (R-t)) at G
  have e:(exp R:ℂ)*(exp (-(R-t)):ℂ)=(exp t:ℂ):=by rw [←Complex.ofReal_mul,←exp_add,show R+ -(R-t)=t by ring]
  unfold density remain slopeEnd lead
  linear_combination ((exp t:ℂ)+2+(exp (-t):ℂ))*G-
      (exp (-2*R):ℂ)*oneEnd (2+q) (R-t)*e

theorem residue_int {z:ℂ}(Z:2≤z.re){R:ℝ}(r:1≤R):Integrable (density z R):=by
  apply (integrable_comp_mul_left_iff _ (show R≠0 by linarith)).mp
  apply ((env_int zero_lt_one).const_mul (price z)).mono' (((dcont z R).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
  exact ae_of_all _ (major z Z r)

theorem second_integral {z:ℂ}(Z:2≤z.re){R:ℝ}(r:1≤R):
    (∫t,(exp R:ℂ)*lead z (R-t)+density z R t)=(exp R:ℂ)/(z-1)+(R:ℂ)*avg z R:=by
  have a:1<z.re:=by linarith
  have J:Integrable (fun t↦lead z (R-t)):=by
    apply Integrable.of_integral_ne_zero;rw [integral_sub_left_eq_self,protected_mass a]
    apply one_div_ne_zero;intro E;have h:=congrArg Complex.re E;simp at h;linarith
  rw [integral_add (J.const_mul _) (residue_int Z r),integral_const_mul,integral_sub_left_eq_self,protected_mass a]
  unfold avg;rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (show 0<R by linarith)),Complex.real_smul,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr (show R≠0 by linarith)]

#print axioms exact_sub
#print axioms second_integral
end AdS5CFT4.SUSY.ExchangeLC
