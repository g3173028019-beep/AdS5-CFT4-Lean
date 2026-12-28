import AdS5CFT4.SUSY.HahnEulerWave
import AdS5CFT4.SUSY.HahnResidue

/-! # Rational tree supergravity exchange in the leading-twist channel
At s=4 the three simple exchange denominators are 8(1−q²).
Two inverse gamma recurrences reduce this to two distinct positive
Euler profiles. The result is a single beta-average with numerators
(4,3), not the scalar-contact average (4,4). -/
open MeasureTheory Real Filter FourierTransform
open scoped FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.Hahn
open BetaContour StrongIntegrated AdS4CFT3.MellinContactDoubleFourier

def sgWave (V:ℝ):ℂ:= -(V:ℂ)⁻¹^2*∫t,W 2 2 (log V) t*(8*sg 2 (freq t) (-freq t))
def sgEuler (z x:ℝ):=density 3 3 x/(1-z*sigmoid x)^4

theorem rational (t:ℝ):8*sg 2 (freq t) (-freq t)=1/((1+freq t)*(1-freq t)):=by
  have P:(1:ℂ)+freq t≠0:=by intro h;have X:=congrArg Complex.re h;norm_num [freq] at X
  have Q:(1:ℂ)-freq t≠0:=by intro h;have X:=congrArg Complex.re h;norm_num [freq] at X
  unfold sg;rw [show (2:ℂ)*freq t-2= -2*(1-freq t) by ring,show (2:ℂ)*(-freq t)-2= -2*(1+freq t) by ring]
  norm_num;field_simp [P,Q];ring
theorem lowGamma (t:ℝ):pair 2 2 t=((1+freq t)*(1-freq t))*pair 1 1 t:=by
  have J:=shifted (a:=1) (b:=1) (by norm_num) (by norm_num) t
  have K:=shifted (a:=1) (b:=2) (by norm_num) (by norm_num) t
  norm_num at J K;rw [K.1,J.2];ring

theorem sg_reduced (v t:ℝ):W 2 2 v t*(8*sg 2 (freq t) (-freq t))=
    phase t v*(pair 1 1 t*pair 2 2 t):=by
  have N:((1+freq t)*(1-freq t))≠0:=by
    apply mul_ne_zero <;> intro h <;> have H:=congrArg Complex.re h <;> norm_num [freq] at H
  rw [rational];unfold W
  calc _=phase t v*(pair 2 2 t/((1+freq t)*(1-freq t)))*pair 2 2 t:=by ring
       _=_:=by rw [div_eq_iff N |>.2 (show pair 2 2 t=pair 1 1 t*((1+freq t)*(1-freq t)) by rw [lowGamma];ring)];ring

theorem mixed_glue (v:ℝ):
    (∫t,phase t v*(pair 1 1 t*pair 2 2 t))=
    ((Gamma 2*Gamma 4:ℝ):ℂ)*∫x,profile 2 2 x*profile 1 1 (x+v):=by
  have H:=translated (modF 1 1 v) (profile 2 2) (mod_cont (by norm_num) (by norm_num) v) (cp _ _) (mod_int (by norm_num) (by norm_num) v) (ip (by norm_num) (by norm_num)) 0
  simp only [add_zero,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at H
  simp_rw [mod_transform (a:=1) (b:=1) (by norm_num) (by norm_num)] at H
  rw [←H,←integral_const_mul];apply integral_congr_ae;filter_upwards with x
  rw [pair_ft (a:=1) (b:=1) (by norm_num) (by norm_num),pair_ft (a:=2) (b:=2) (by norm_num) (by norm_num)]
  unfold modF;norm_num;ring

theorem swap_reduced (v:ℝ):
    (∫t,phase t v*(pair 1 1 t*pair 2 2 t))=
    ((Gamma 2*Gamma 4:ℝ):ℂ)*∫x,profile 1 1 x*profile 2 2 (x+v):=by
  have H:=translated (modF 2 2 v) (profile 1 1) (mod_cont (by norm_num) (by norm_num) v) (cp _ _) (mod_int (by norm_num) (by norm_num) v) (ip (by norm_num) (by norm_num)) 0
  simp only [add_zero,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at H
  simp_rw [mod_transform (a:=2) (b:=2) (by norm_num) (by norm_num)] at H
  rw [←H,←integral_const_mul];apply integral_congr_ae;filter_upwards with x
  rw [pair_ft (a:=1) (b:=1) (by norm_num) (by norm_num),pair_ft (a:=2) (b:=2) (by norm_num) (by norm_num)]
  unfold modF;norm_num;ring

theorem mixed_euler {V:ℝ}(p:0<V)(x:ℝ):profile 1 1 x*profile 2 2 (x+log V)=((V^2*sgEuler (1-V) x:ℝ):ℂ):=by
  change profile ((1:ℕ):ℝ) ((1:ℕ):ℝ) x*profile ((2:ℕ):ℝ) ((2:ℕ):ℝ) (x+log V)=_
  rw [nat_profile,nat_profile,←Complex.ofReal_mul];congr 1
  let d:=1-(1-V)*sigmoid x
  have dn:d≠0:=by
    have h:=sigmoid_lt_one x;have v:=mul_pos p (sigmoid_pos x);unfold d;exact (by linarith:0<1-(1-V)*sigmoid x).ne'
  have S:sigmoid (x+log V)=V*sigmoid x/d:=by rw [sigmoid_shift,exp_log p]
  have T:1-sigmoid (x+log V)=(1-sigmoid x)/d:=by rw [S];apply (eq_div_iff dn).mpr;rw [sub_mul,one_mul,div_mul_cancel₀ _ dn];unfold d;ring
  unfold sgEuler density;rw [T,S];change _=V^2*(sigmoid x^3*(1-sigmoid x)^3/d^4)
  field_simp [dn]

theorem sg_integral {V:ℝ}(p:0<V):
    sgWave V=(-(6:ℝ)*(∫x,sgEuler (1-V) x):ℝ):=by
  unfold sgWave;simp_rw [sg_reduced];rw [swap_reduced]
  simp_rw [mixed_euler p]
  have C:(∫x,(V^2*sgEuler (1-V) x:ℝ):ℂ)=((V^2*(∫x,sgEuler (1-V) x):ℝ):ℂ):=by
    rw [←integral_const_mul];exact integral_ofReal
  rw [C];norm_num [show Gamma 4=6 by norm_num [show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr p.ne']

#print axioms sg_integral
end AdS5CFT4.SUSY.Hahn
