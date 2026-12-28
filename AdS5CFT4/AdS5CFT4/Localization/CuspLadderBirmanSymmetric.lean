import AdS5CFT4.Localization.CuspLadderBirmanCompact
/-! Actual two-variable Fubini pairing for the compact integral
operator. It is real symmetric, and replacing a measured vector
by its pointwise modulus never decreases the absolute Rayleigh
numerator. No abstract positivity of an unspecified kernel. -/
noncomputable section
open Real Set Filter MeasureTheory Function
open scoped Topology ENNReal InnerProductSpace
namespace AdS5CFT4.Localization.LadderBirman
variable (μ:Measure ℝ) [IsProbabilityMeasure μ]

def pairingDensity(a:ℝ)(f g:Hilbert μ)(z:ℝ×ℝ):ℝ:=kernel a z.1 z.2*f z.2*g z.1

lemma pairing_int(a:ℝ)(f g:Hilbert μ):Integrable (pairingDensity μ a f g) (μ.prod μ):=by
  have M:Continuous (fun z:ℝ×ℝ=>kernel a z.1 z.2):=by unfold kernel;fun_prop
  have U:AEStronglyMeasurable (fun z:ℝ×ℝ=>f z.2) (μ.prod μ):=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have V:AEStronglyMeasurable (fun z:ℝ×ℝ=>g z.1) (μ.prod μ):=
    (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  unfold pairingDensity
  apply Integrable.mono' ((f_int μ g).norm.mul_prod (f_int μ f).norm) ((M.aestronglyMeasurable.mul U).mul V)
  apply ae_of_all
  intro z
  change ‖kernel a z.1 z.2*f z.2*g z.1‖≤‖g z.1‖*‖f z.2‖
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (kernel_pos a z.1 z.2).le]
  have P:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (kernel_le a z.1 z.2) (norm_nonneg (f z.2))) (norm_nonneg (g z.1))
  simpa only [one_mul,mul_comm] using P

theorem actual_pairing(a:ℝ)(f g:Hilbert μ):
    inner ℝ (operator μ a f) g=∫z,pairingDensity μ a f g z ∂μ.prod μ:=by
  rw [MeasureTheory.L2.inner_def,integral_prod _ (pairing_int μ a f g)]
  apply integral_congr_ae
  filter_upwards [operator_ae μ a f] with x X
  change inner ℝ (operator μ a f x) (g x)=∫y,pairingDensity μ a f g (x,y) ∂μ
  rw [RCLike.inner_apply',X]
  change action μ a f x*g x=_
  rw [actual_action,←integral_mul_const]
  rfl

theorem operator_symmetric(a:ℝ):(operator μ a:Hilbert μ→ₗ[ℝ]Hilbert μ).IsSymmetric:=by
  intro f g
  change inner ℝ (operator μ a f) g=inner ℝ f (operator μ a g)
  rw [real_inner_comm (operator μ a g) f,actual_pairing,actual_pairing,←integral_prod_swap (pairingDensity μ a g f)]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  unfold pairingDensity
  rw [kernel_symm a z.1 z.2]
  change kernel a z.2 z.1*f z.2*g z.1=kernel a z.2 z.1*g z.1*f z.2
  ring

lemma abs_norm(f:Hilbert μ):‖|f|‖=‖f‖:=by
  have E:‖|f|‖^2=‖f‖^2:=by
    rw [norm_sq_measure,norm_sq_measure]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_abs f] with x X
    rw [X,sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 E

lemma abs_pairing(a:ℝ)(f:Hilbert μ):
    |inner ℝ (operator μ a f) f| ≤ inner ℝ (operator μ a |f|) |f|:=by
  rw [actual_pairing,actual_pairing]
  apply (abs_integral_le_integral_abs).trans_eq
  apply integral_congr_ae
  have X:∀ᵐz ∂μ.prod μ,(|f|:Hilbert μ) z.1=|f z.1|:=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_abs f)
  have Y:∀ᵐz ∂μ.prod μ,(|f|:Hilbert μ) z.2=|f z.2|:=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_abs f)
  filter_upwards [X,Y] with z X Y
  unfold pairingDensity
  rw [X,Y,abs_mul,abs_mul,abs_of_pos (kernel_pos a z.1 z.2)]

#print axioms operator_symmetric
#print axioms abs_pairing
end AdS5CFT4.Localization.LadderBirman
