import AdS5CFT4.SUSY.CrossRatioLaplace
import AdS5CFT4.SUSY.SchwingerRiesz

/-! # Connecting the true four-dimensional position and Mellin kernels
The joint Schwinger integral has two real positive scales and the two
original cross ratios. Its position marginal is the measured Gaussian
heat law, and its scale marginal gives the two original propagators.
The absolute four-variable bound is itself the convergent beta density. -/
open Set MeasureTheory Real Filter
noncomputable section
namespace AdS5CFT4.SUSY.Schwinger
open IntegratedFrame CrossHeat BetaContour

def rho (a b:ℂ)(z:ℝ×ℝ):=(sqrt (disc z.2 z.1):ℂ)*powc z.2 (-a)*powc z.1 (-b)
def joint (a b:ℂ)(s z:ℝ×ℝ):=powc s.2 (a-1)*powc s.1 (b-1)*(w s.2 s.1 z.2 z.1:ℂ)

instance : SigmaFinite scales := by unfold scales;infer_instance

theorem pos2:∀ᵐ z∂scales,0<z.1 ∧ 0<z.2:=by
  apply (Measure.ae_prod_iff_ae_ae (by change MeasurableSet ((Ioi 0) ×ˢ (Ioi 0));exact measurableSet_Ioi.prod measurableSet_Ioi)).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with v hv
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
  exact ⟨hv,hu⟩

theorem real_heat {s:ℝ×ℝ}(h:0<s.1 ∧ 0<s.2):
    (∫z:ℝ×ℝ,w s.2 s.1 z.2 z.1 ∂scales)=2*π/(s.2+s.1)^2*exp (-(s.2*s.1/(s.2+s.1))):=by
  rw [scales,integral_prod _ (heat_joint h.2 h.1)];exact transform_heat (add_pos h.2 h.1)
theorem sq_pow {v:ℝ}(V:0<v):powc v (-2)=((1/v^2:ℝ):ℂ):=by
  rw [show (-2:ℂ)=((-2:ℝ):ℂ) by push_cast;rfl,pc_real V]
  congr 1;rw [rpow_neg V.le,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,rpow_natCast,one_div]

theorem x_marginal (a b:ℂ){s:ℝ×ℝ}(h:0<s.1 ∧ 0<s.2):
    (∫z,joint a b s z ∂scales)=(2*π:ℝ)*sPair a b s:=by
  unfold joint sPair shape
  have W:(∫z:ℝ×ℝ,(w s.2 s.1 z.2 z.1:ℂ) ∂scales)=(((∫z:ℝ×ℝ,w s.2 s.1 z.2 z.1 ∂scales):ℝ):ℂ):=integral_ofReal
  rw [integral_const_mul,W,real_heat h,sq_pow (add_pos h.2 h.1)];push_cast;ring

theorem x_norm (a b:ℂ){s:ℝ×ℝ}(h:0<s.1 ∧ 0<s.2):
    (∫z,‖joint a b s z‖ ∂scales)=(2*π)*‖sPair a b s‖:=by
  have E:∀z:ℝ×ℝ,‖joint a b s z‖=‖powc s.2 (a-1)*powc s.1 (b-1)‖*w s.2 s.1 z.2 z.1:=by
    intro z;unfold joint;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold w;positivity)]
  simp_rw [E];rw [integral_const_mul,real_heat h]
  unfold sPair shape;rw [sq_pow (add_pos h.2 h.1)]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤1/(s.2+s.1)^2),
    abs_of_pos (exp_pos _)];ring

theorem whole_int {a b:ℂ}(C:0<(cut a b).re)(A:0<(2-a).re)(B:0<(2-b).re):
    Integrable (Function.uncurry (joint a b)) (scales.prod scales):=by
  apply (integrable_prod_iff (by unfold Function.uncurry joint powc w disc;fun_prop)).mpr
  constructor
  · filter_upwards [pos2] with s hs
    change Integrable (fun z:ℝ×ℝ↦(powc s.2 (a-1)*powc s.1 (b-1))*(w s.2 s.1 z.2 z.1:ℂ)) (half.prod half)
    exact ((heat_joint hs.2 hs.1).ofReal).const_mul _
  · apply ((original_int C A B).norm.const_mul (2*π)).congr
    filter_upwards [pos2] with s hs
    exact (x_norm a b hs).symm

theorem s_marginal {a b:ℂ}(A:0<a.re)(B:0<b.re){z:ℝ×ℝ}(h:0<z.1 ∧ 0<z.2):
    (∫s,joint a b s z ∂scales)=(Complex.Gamma a*Complex.Gamma b)*rho a b z := by
  let f:=fun y:ℝ↦powc y (b-1)*(exp (-(z.1*y)):ℂ)
  let g:=fun y:ℝ↦powc y (a-1)*(exp (-(z.2*y)):ℂ)
  have E (s:ℝ×ℝ):joint a b s z=(sqrt (disc z.2 z.1):ℂ)*(f s.1*g s.2):=by
    unfold joint w f g;rw [mul_comm s.2 z.2,mul_comm s.1 z.1,neg_add,exp_add];push_cast;ring
  simp_rw [E];rw [integral_const_mul,scales,integral_prod_mul]
  unfold f g rho half
  rw [euler_gamma B h.1,euler_gamma A h.2];ring

theorem identity {a b:ℂ}(a0:0<a.re)(b0:0<b.re)(C:0<(cut a b).re)(A:0<(2-a).re)(B:0<(2-b).re):
    (Complex.Gamma a*Complex.Gamma b)*(∫z,rho a b z ∂scales)=
      (2*π:ℝ)*(ratio (2-b) (2-a)*Complex.Gamma (cut a b)):=by
  have S:=integral_integral_swap (f:=joint a b) (whole_int C A B)
  have X:(∫s,∫z,joint a b s z ∂scales ∂scales)=(2*π:ℝ)*(∫s,sPair a b s ∂scales):=by
    rw [←integral_const_mul];apply integral_congr_ae
    filter_upwards [pos2] with s hs;exact x_marginal a b hs
  have V:(∫z,∫s,joint a b s z ∂scales ∂scales)=(Complex.Gamma a*Complex.Gamma b)*(∫z,rho a b z ∂scales):=by
    rw [←integral_const_mul];apply integral_congr_ae
    filter_upwards [pos2] with z hz;exact s_marginal a0 b0 hz
  rw [X,V,two_scale C A B] at S;exact S.symm

theorem rho_int {a b:ℂ}(a0:0<a.re)(b0:0<b.re)(C:0<(cut a b).re)(A:0<(2-a).re)(B:0<(2-b).re):
    Integrable (rho a b) scales:=by
  let c:=Complex.Gamma a*Complex.Gamma b
  have n:c≠0:=mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos a0) (Complex.Gamma_ne_zero_of_re_pos b0)
  apply ((whole_int C A B).integral_prod_right.const_mul c⁻¹).congr
  filter_upwards [pos2] with z hz
  change c⁻¹*(∫s,joint a b s z ∂scales)=rho a b z
  rw [s_marginal a0 b0 hz];change c⁻¹*(c*rho a b z)=_;field_simp

#print axioms identity
#print axioms rho_int
end AdS5CFT4.SUSY.Schwinger
