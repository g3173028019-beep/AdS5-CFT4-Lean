import AdS5CFT4.SUSY.StrongContourMeasure

/-! # Leading-twist collinear Mellin contour and its Fourier glue
For the actual squared vertical Gamma pairs, a change of real contour
offset is proved from positive Euler densities. No informal closure of
a contour or omission of a vertical boundary term is required. -/
open Real Set MeasureTheory FourierTransform
open scoped FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.Hahn
open BetaContour StrongIntegrated AdS4CFT3.MellinContactDoubleFourier

def wave (a b v:ℝ):ℂ:=∫t,phase t v*(pair a b t)^2
def glu (a b v:ℝ):ℂ:=∫x,profile a b x*profile b a (x+v)
def modF (a b v:ℝ)(t:ℝ):=phase t v*𝓕 (profile a b) t

theorem mod_cont {a b:ℝ}(A:0<a)(B:0<b)(v:ℝ):Continuous (modF a b v):=
  (by unfold phase;fun_prop:Continuous (fun t:ℝ↦phase t v)).mul (ft_cont A B)
theorem mod_int {a b:ℝ}(A:0<a)(B:0<b)(v:ℝ):Integrable (modF a b v):=by
  apply (int_transform A B).norm.mono' (mod_cont A B v).aestronglyMeasurable
  filter_upwards with x;unfold modF;rw [norm_mul,phase_norm,one_mul]

theorem mod_transform {a b:ℝ}(A:0<a)(B:0<b)(v x:ℝ):
    𝓕 (modF a b v) x=profile b a (x+v):=by
  rw [formula,←double A B (x+v),formula];apply integral_congr_ae;filter_upwards with t
  unfold modF;rw [phase_add];ring

theorem glued {a b:ℝ}(A:0<a)(B:0<b)(v:ℝ):wave a b v=((Gamma (a+b):ℝ):ℂ)^2*glu a b v := by
  have H:=translated (modF a b v) (profile a b) (mod_cont A B v) (cp a b) (mod_int A B v) (ip A B) 0
  simp only [add_zero,phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul] at H
  simp_rw [mod_transform A B] at H
  unfold wave glu
  calc _=((Gamma (a+b):ℝ):ℂ)^2*∫x,modF a b v x*𝓕 (profile a b) x:=by
          rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t
          rw [pair_ft A B];unfold modF;ring
       _=_:=by rw [H]

theorem tilt (n a x:ℝ):profile (n+a) (n-a) x=Complex.exp ((a*x:ℝ):ℂ)*profile n n x:=by
  unfold profile L;rw [←Complex.exp_add];congr 1;push_cast
  have H:((X x:ℂ)-(Y x:ℂ))=x:=by exact_mod_cast logit x
  linear_combination (a:ℂ)*H

theorem change_line {n a:ℝ}(p:0<n+a)(q:0<n-a)(v:ℝ):
    wave (n+a) (n-a) v=Complex.exp ((-a*v:ℝ):ℂ)*wave n n v:=by
  have N:0<n:=by linarith
  rw [glued p q,glued N N,show n+a+(n-a)=n+n by ring]
  unfold glu
  have W (x:ℝ):profile (n+a) (n-a) x*profile (n-a) (n+a) (x+v)=
      Complex.exp ((-a*v:ℝ):ℂ)*(profile n n x*profile n n (x+v)):=by
    rw [tilt,show profile (n-a) (n+a) (x+v)=Complex.exp (((-a)*(x+v):ℝ):ℂ)*profile n n (x+v) by
       simpa only [←sub_eq_add_neg,sub_neg_eq_add] using tilt n (-a) (x+v)]
    rw [show Complex.exp ((-a*v:ℝ):ℂ)=Complex.exp ((a*x:ℝ):ℂ)*Complex.exp ((-a*(x+v):ℝ):ℂ) by rw [←Complex.exp_add];congr 1;push_cast;ring];ring
  simp_rw [W];rw [integral_const_mul];ring

theorem origin {n:ℝ}(h:0<n):wave n n 0=(Gamma (n+n):ℂ)^4/Gamma ((n+n)+(n+n)):=by
  rw [glued h h];unfold glu;simp only [add_zero];simp_rw [combine]
  rw [integral_profile (add_pos h h) (add_pos h h)];push_cast;ring

#print axioms change_line
#print axioms origin
end AdS5CFT4.SUSY.Hahn
