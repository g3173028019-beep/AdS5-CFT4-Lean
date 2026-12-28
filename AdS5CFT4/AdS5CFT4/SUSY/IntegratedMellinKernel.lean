import AdS5CFT4.SUSY.TwoCenterBridge
import AdS5CFT4.SUSY.StrongContourMeasure

/-! # The exact two-center position-space Mellin character
This computes the original Euclidean moment at *every pair of vertical
frequencies*, with a single absolutely-integrable absolute value. The
six-Gamma contour is the outcome of integrating that position kernel. -/
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.SUSY.StrongIntegrated
open Schwinger BetaContour IntegratedFrame

def realShape (z:ℝ×ℝ):=rho (b₀:ℝ) (b₀:ℝ) z
def charShape (s z:ℝ×ℝ):=rho (2-P s.2) (2-P s.1) z
def input (M:Amp)(s:ℝ×ℝ):=
  (Complex.Gamma (2-P s.2)*Complex.Gamma (2-P s.1)*Complex.Gamma (2-P (-(s.2+s.1))))^2*M (P s.2) (P s.1) (P (-(s.2+s.1)))
def mixed (M:Amp)(s z:ℝ×ℝ):=input M s*charShape s z

theorem real_strip : Integrable realShape scales :=
  rho_int (by norm_num) (by norm_num) (by norm_num [cut]) (by norm_num) (by norm_num)
theorem leg_re (t:ℝ):(2-P t).re=b₀:=by rw [Complex.sub_re,re_p];norm_num
theorem cutP (x y:ℝ):cut (2-P x) (2-P y)=P (-(x+y)) := by unfold cut;linear_combination -(constraint x y)
theorem shapeL1 (s:ℝ×ℝ):Integrable (charShape s) scales :=
  rho_int (by rw [leg_re];norm_num) (by rw [leg_re];norm_num) (by rw [cutP,re_p];norm_num)
    (by rw [sub_sub_cancel,re_p];norm_num) (by rw [sub_sub_cancel,re_p];norm_num)

theorem vertical_norm (s:ℝ×ℝ){z:ℝ×ℝ}(h:0<z.1∧0<z.2):‖charShape s z‖=‖realShape z‖:=by
  unfold charShape realShape rho
  simp only [norm_mul,pc_norm _ _ h.1,pc_norm _ _ h.2,Complex.neg_re,leg_re,Complex.ofReal_re]

theorem leg_pair (t:ℝ):Complex.Gamma (P t)*Complex.Gamma (2-P t)=BetaContour.pair p₀ b₀ t := by
  unfold BetaContour.pair;rw [show 2-P t=(b₀:ℝ)-freq t by unfold P;push_cast;ring];rfl

theorem central_nz (t:ℝ):Complex.Gamma (2-P t)≠0:=Complex.Gamma_ne_zero_of_re_pos (by rw [leg_re];norm_num)
theorem gamma_marginal (M:Amp)(s:ℝ×ℝ):
    (∫z,mixed M s z ∂scales)=(2*π:ℝ)*obs M s := by
  have H:=identity (a:=2-P s.2) (b:=2-P s.1) (by rw [leg_re];norm_num) (by rw [leg_re];norm_num)
      (by rw [cutP,re_p];norm_num) (by rw [sub_sub_cancel,re_p];norm_num) (by rw [sub_sub_cancel,re_p];norm_num)
  rw [sub_sub_cancel,sub_sub_cancel,ratio,cutP,show P s.1+P s.2=2-P (-(s.2+s.1)) by linear_combination constraint s.2 s.1] at H
  have J:(∫z,charShape s z ∂scales)=
      (2*π:ℝ)*(Complex.Gamma (P s.1)*Complex.Gamma (P s.2)/Complex.Gamma (2-P (-(s.2+s.1)))*Complex.Gamma (P (-(s.2+s.1)))) /
      (Complex.Gamma (2-P s.2)*Complex.Gamma (2-P s.1)) := by
    apply (eq_div_iff (mul_ne_zero (central_nz _) (central_nz _))).mpr;rw [mul_comm];exact H
  unfold mixed;rw [integral_const_mul,J]
  unfold input obs kernel
  rw [←leg_pair,←leg_pair,←leg_pair]
  field_simp [central_nz] <;> ring

theorem mixed_int {M:Amp}(m:Measurable (input M))(I:Integrable (input M) (volume.prod volume)):
    Integrable (Function.uncurry (mixed M)) ((volume.prod volume).prod scales):=by
  have U:Measurable (fun w:(ℝ×ℝ)×(ℝ×ℝ)↦charShape w.1 w.2):=by unfold charShape rho powc P freq disc;fun_prop
  apply (integrable_prod_iff ((m.comp measurable_fst).mul U).aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall (fun s↦(shapeL1 s).const_mul (input M s))
  · apply (I.norm.mul_const (∫z,‖realShape z‖ ∂scales)).congr
    filter_upwards with s;rw [←integral_const_mul];apply integral_congr_ae
    filter_upwards [pos2] with z hz
    change ‖input M s‖*‖realShape z‖=‖input M s*charShape s z‖
    rw [norm_mul,vertical_norm s hz]

#print axioms gamma_marginal
#print axioms mixed_int
end AdS5CFT4.SUSY.StrongIntegrated
