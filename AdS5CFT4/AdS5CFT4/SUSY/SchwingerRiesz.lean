import AdS5CFT4.SUSY.SchwingerFactorization

/-! # The measured complex two-scale integral
Absolute integrability is obtained in the factorized positive chart
and transported back. Thus no order-of-integration step is implicit. -/
open Set MeasureTheory Real Filter
noncomputable section
namespace AdS5CFT4.SUSY.Schwinger
open IntegratedFrame BetaContour

def scales:=half.prod half
def sPair (a b:ℂ)(z:ℝ×ℝ):=shape a b z.2 z.1

theorem dilR (f:ℝ→ℝ){c:ℝ}(C:0<c):(∫x,c*f (c*x) ∂half)=∫x,f x ∂half := by
  rw [integral_const_mul];simpa only [half,mul_zero,smul_eq_mul] using integral_comp_mul_left_Ioi' f 0 C

theorem nrow (a b:ℂ)(z:ℝ)(Z:0<z):
    (∫B,‖fact a b z B‖ ∂half)=‖betaP (2-b) (2-a) z‖*(∫t,‖gam (cut a b) t‖ ∂half):=by
  unfold fact;simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rate_pos Z)]
  rw [integral_const_mul,dilR (fun t↦‖gam (cut a b) t‖) (rate_pos Z)]

theorem fact_int {a b:ℂ}(C:0<(cut a b).re)(A:0<(2-a).re)(B:0<(2-b).re):
    Integrable (fun z:ℝ×ℝ↦fact a b z.1 z.2) scales:=by
  apply (integrable_prod_iff (by unfold fact betaP gam powc rate;fun_prop)).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    apply Integrable.of_integral_ne_zero;rw [fact_row hz C]
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) (Complex.Gamma_ne_zero_of_re_pos C)
  · apply ((b_int B A).norm.mul_const (∫t,‖gam (cut a b) t‖ ∂half)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    exact (nrow a b z hz).symm

theorem dil_int {f:ℝ→ℂ}{c:ℝ}(C:0<c):
    Integrable f half ↔ Integrable (fun x↦(c:ℂ)*f (c*x)) half := by
  change IntegrableOn f (Ioi (0:ℝ)) ↔ IntegrableOn _ (Ioi (0:ℝ))
  have im:(fun x:ℝ↦c*x) '' Ioi 0=Ioi 0:=by
    ext y;constructor
    · rintro ⟨x,h,rfl⟩;exact mul_pos C h
    · intro H;exact ⟨y/c,div_pos H C,by field_simp⟩
  conv_lhs => rw [←im,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (f':=fun _↦c) (fun t _↦by simpa using ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt)
    (mul_right_injective₀ C.ne').injOn]
  simp only [abs_of_pos C,Complex.real_smul]

theorem original_int {a b:ℂ}(C:0<(cut a b).re)(A:0<(2-a).re)(B:0<(2-b).re):
    Integrable (sPair a b) scales:=by
  have I:=fact_int C A B
  have J:= (integrable_prod_iff' I.aestronglyMeasurable).mp I
  apply (integrable_prod_iff (by unfold sPair shape powc;fun_prop)).mpr
  constructor
  · filter_upwards [J.1,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y ie hy
    apply (dil_int hy).mpr;apply ie.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    exact (algebra hz hy a b).symm
  · apply J.2.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    change _=∫z,‖shape a b z y‖ ∂half
    rw [←dilR (fun z↦‖shape a b z y‖) hy]
    apply setIntegral_congr_fun measurableSet_Ioi;intro z hz
    have V:=congrArg norm (algebra hz hy a b)
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<y from hy)] using V.symm

theorem two_scale {a b:ℂ}(C:0<(cut a b).re)(A:0<(2-a).re)(B:0<(2-b).re):
    ∫z,sPair a b z ∂scales=ratio (2-b) (2-a)*Complex.Gamma (cut a b) := by
  unfold scales;rw [integral_prod _ (original_int C A B)]
  have E:(∫y,∫x,shape a b x y ∂half ∂half)=(∫y,∫x,fact a b x y ∂half ∂half):=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hy↦scaled_row hy a b)
  change (∫y,∫x,shape a b x y ∂half ∂half)=_
  rw [E,integral_integral_swap (f:=fun y x↦fact a b x y) (fact_int C A B).swap]
  rw [←beta_prime B A,←integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hz↦fact_row hz C)

#print axioms two_scale
end AdS5CFT4.SUSY.Schwinger
