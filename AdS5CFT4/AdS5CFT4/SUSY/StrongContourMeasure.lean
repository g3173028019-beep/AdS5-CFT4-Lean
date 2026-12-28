import AdS5CFT4.SUSY.StrongIntegratedSeeds

/-! # Absolute measure of the shifted double-contour kernels
Joint absolute convergence matters when adding contact interactions.
It follows from two integrable vertical pairs and the uniform Fourier
bound on the third, coupled, pair. -/
open MeasureTheory Real FourierTransform
open scoped FourierTransform
noncomputable section
namespace AdS5CFT4.SUSY.StrongIntegrated
open BetaContour

def coupled (a b c d e f:ℝ)(v:ℝ×ℝ):=pair a b v.2*pair c d v.1*pair e f (-(v.2+v.1))
def obs (M:Amp)(v:ℝ×ℝ):=kernel v.2 v.1*M (P v.2) (P v.1) (P (-(v.2+v.1)))
def absolute (M:Amp):=Integrable (obs M) (volume.prod volume)

theorem pair_int {a b:ℝ}(ha:0<a)(hb:0<b):Integrable (pair a b):=by
  apply ((int_transform ha hb).const_mul (Gamma (a+b):ℂ)).congr
  exact .of_forall (fun ξ↦(pair_ft ha hb ξ).symm)
theorem pair_cont {a b:ℝ}(ha:0<a)(hb:0<b):Continuous (pair a b):=by
  rw [show pair a b=(fun ξ↦(Gamma (a+b):ℂ)*𝓕 (profile a b) ξ) from funext (pair_ft ha hb)]
  exact continuous_const.mul (ft_cont ha hb)

theorem six_int {a b c d e f:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)(he:0<e)(hf:0<f):
    Integrable (coupled a b c d e f) (volume.prod volume):=by
  let C:=‖(Gamma (e+f):ℂ)‖*(∫x,‖profile e f x‖)
  have B (x:ℝ):‖pair e f x‖≤C:=by
    rw [pair_ft he hf,norm_mul];exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ x) (norm_nonneg _)
  have I:=((pair_int hc hd).norm.mul_prod (pair_int ha hb).norm).mul_const C
  apply I.mono' (Continuous.aestronglyMeasurable (by unfold coupled;exact ((pair_cont ha hb).comp continuous_snd |>.mul ((pair_cont hc hd).comp continuous_fst)).mul ((pair_cont he hf).comp ((continuous_snd.add continuous_fst).neg))))
  filter_upwards with x
  change ‖pair a b x.2*pair c d x.1*pair e f _‖≤(‖pair c d x.1‖*‖pair a b x.2‖)*C
  rw [norm_mul,norm_mul,mul_comm ‖pair a b x.2‖]
  exact mul_le_mul_of_nonneg_left (B _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem mark_abs (i j k:ℕ):absolute (marked i j k):=by
  apply (six_int (a:=p₀+i) (b:=b₀) (c:=p₀+j) (d:=b₀) (e:=p₀+k) (f:=b₀) (by positivity) (by norm_num) (by positivity) (by norm_num) (by positivity) (by norm_num)).congr
  filter_upwards with z
  unfold coupled obs kernel marked
  rw [←shift_mark,←shift_mark,←shift_mark];ring

theorem joint {M:Amp}(h:absolute M):contour M= -(1/2:ℂ)*∫z,obs M z ∂volume.prod volume := by
  unfold contour;rw [integral_prod _ h];rfl

theorem add_abs {F G:Amp}(h:absolute F)(j:absolute G):absolute (fun x y z↦F x y z+G x y z):=by
  apply (h.add j).congr;filter_upwards with z;unfold obs;simp only [Pi.add_apply,mul_add]
theorem scale_abs {F:Amp}(h:absolute F)(c:ℂ):absolute (fun x y z↦c*F x y z):=by
  apply (h.const_mul c).congr;filter_upwards with z;unfold obs;ring

theorem add_value {F G:Amp}(h:absolute F)(j:absolute G):
    contour (fun x y z↦F x y z+G x y z)=contour F+contour G:=by
  rw [joint (add_abs h j),joint h,joint j,←mul_add,←integral_add h j]
  congr 1;apply integral_congr_ae;filter_upwards with z;unfold obs;ring
theorem scale_value {F:Amp}(h:absolute F)(c:ℂ):
    contour (fun x y z↦c*F x y z)=c*contour F:=by
  rw [joint (scale_abs h c),joint h,mul_left_comm c]
  apply congrArg (fun v:ℂ↦ -(1/2:ℂ)*v);rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with z;unfold obs;ring

#print axioms mark_abs
end AdS5CFT4.SUSY.StrongIntegrated
