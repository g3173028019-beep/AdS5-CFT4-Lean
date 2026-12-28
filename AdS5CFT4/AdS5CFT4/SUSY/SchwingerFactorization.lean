import AdS5CFT4.SUSY.PositiveMellinPowers
import AdS5CFT4.SUSY.IntegratedPermutations

/-! # Factorizing the two positive Schwinger scales without residues
z=A/B and t=AB/(A+B) turn the complete weighted measure into a genuine
beta-prime density in z times a Gamma density in t. The intermediate
Jacobian is positive and one-dimensional at each step. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.Schwinger
open IntegratedFrame BetaContour

def cut (a b:ℂ):=a+b-2
def rate (z:ℝ):=z/(1+z)
def gam (c:ℂ)(t:ℝ):=powc t (c-1)*(exp (-t):ℂ)
def shape (a b:ℂ)(A B:ℝ):=powc A (a-1)*powc B (b-1)*powc (A+B) (-2)*(exp (-(A*B/(A+B))):ℂ)
def fact (a b:ℂ)(z B:ℝ):=betaP (2-b) (2-a) z*((rate z:ℂ)*gam (cut a b) (rate z*B))

theorem rate_pos {z:ℝ}(Z:0<z):0<rate z:=div_pos Z (by positivity)
theorem g_total {c:ℂ}(C:0<c.re):∫t,gam c t ∂half=Complex.Gamma c := by
  have H:=euler_gamma C zero_lt_one
  simpa only [gam,half,one_mul,powc,log_one,Complex.ofReal_zero,zero_mul,Complex.exp_zero] using H
theorem g_int {c:ℂ}(C:0<c.re):Integrable (gam c) half := by
  apply Integrable.of_integral_ne_zero;rw [g_total C];exact Complex.Gamma_ne_zero_of_re_pos C
theorem b_int {c d:ℂ}(C:0<c.re)(D:0<d.re):Integrable (betaP c d) half:=by
  apply Integrable.of_integral_ne_zero;rw [half,beta_prime C D,ratio]
  exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos C) (Complex.Gamma_ne_zero_of_re_pos D))
    (Complex.Gamma_ne_zero_of_re_pos (by simpa using add_pos C D))

theorem algebra {z B:ℝ}(Z:0<z)(b0:0<B)(a b:ℂ):
    (B:ℂ)*shape a b (B*z) B=fact a b z B := by
  have S:0<1+z:=by positivity
  have R:=rate_pos Z
  have S':B*z+B=B*(1+z):=by ring
  have J:(B*z)*B/(B*z+B)=rate z*B:=by unfold rate;rw [S'];field_simp [b0.ne',S.ne']
  unfold shape fact betaP gam
  rw [J,S',pc_mul b0 Z,pc_mul b0 S,pc_mul R b0,←pc_one b0,←pc_one R,
    show powc (rate z) 1=powc z 1*powc (1+z) (-1) by exact pc_div Z S _,
    show powc (rate z) (cut a b-1)=powc z (cut a b-1)*powc (1+z) (-(cut a b-1)) by exact pc_div Z S _]
  unfold powc cut
  push_cast
  simp_rw [←Complex.exp_add];congr 1;ring

theorem dil (f:ℝ→ℂ){c:ℝ}(C:0<c):
    (∫x,(c:ℂ)*f (c*x) ∂half)=∫x,f x ∂half := by
  rw [integral_const_mul]
  simpa only [half,mul_zero,Complex.real_smul] using integral_comp_mul_left_Ioi' f 0 C

theorem scaled_row {B:ℝ}(B0:0<B)(a b:ℂ):
    (∫A,shape a b A B ∂half)=∫z,fact a b z B ∂half := by
  rw [←dil (fun A↦shape a b A B) B0];exact setIntegral_congr_fun measurableSet_Ioi (fun z hz↦algebra hz B0 a b)

theorem fact_row {z:ℝ}(Z:0<z){a b:ℂ}(C:0<(cut a b).re):
    (∫B,fact a b z B ∂half)=betaP (2-b) (2-a) z*Complex.Gamma (cut a b):=by
  unfold fact;rw [integral_const_mul,dil _ (rate_pos Z),g_total C]

#print axioms algebra
end AdS5CFT4.SUSY.Schwinger
