import AdS5CFT4.Localization.InstantonRadial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Positive Schwinger parameter of the SU(2) one-box mass source
A Fubini argument on the original eigenvalue ensemble reduces the exact
mass susceptibility at positive coupling to a one-dimensional integral. -/
open MeasureTheory Real Set Filter
noncomputable section
namespace AdS5CFT4.Localization.InstantonSchwinger
open InstantonResidue InstantonMode InstantonRadial

def kernel (y : ℝ) (x : cartan 2) (u : ℝ) := exp (-u)*exp (-(u/(16*y))*(gap x)^2)
def phi (y u : ℝ) := exp (-u)/((1+u/(4*y))*sqrt (1+u/(4*y)))

theorem param {y : ℝ} (h : 0<y) (x : cartan 2) : f y (b x)=∫ u : ℝ in Ioi 0,kernel y x u := by
  have z := b_nn x
  have k : -(1+b x/y)<0 := by linarith only [div_nonneg z h.le]
  have F (u : ℝ) : kernel y x u=exp (-(1+b x/y)*u) := by
    unfold kernel b gap;rw [←exp_add];congr 1;ring
  simp_rw [F];rw [integral_exp_mul_Ioi k];simp only [mul_zero,exp_zero,neg_div_neg_eq];unfold f;field_simp [h.ne']

theorem joint {y : ℝ} (h : 0<y) : Integrable (Function.uncurry (kernel y)) ((weylMeasure 2).prod (volume.restrict (Ioi 0))) := by
  have D := (integrable_const (μ:=weylMeasure 2) (1:ℝ)).mul_prod (integrableOn_exp_neg_Ioi 0)
  apply D.mono' (by apply Measurable.aestronglyMeasurable;unfold Function.uncurry kernel gap;fun_prop)
  have T : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), 0<u := ae_restrict_mem measurableSet_Ioi
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae T] with p hp
  change ‖exp (-p.2)*exp (-(p.2/(16*y))*(gap p.1)^2)‖≤1*exp (-p.2)
  rw [norm_eq_abs,abs_of_nonneg (by positivity),one_mul];apply mul_le_of_le_one_right (exp_pos _).le
  exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))

theorem schwinger {y : ℝ} (h : 0<y) : H y= -4+∫ u in Ioi 0,phi y u := by
  unfold H avg;simp_rw [param h];rw [integral_integral_swap (joint h),←integral_div];congr 1
  apply setIntegral_congr_fun measurableSet_Ioi;intro u hu
  have L := laplace (u:=u/(16*y)) (by have := hu.out;positivity)
  unfold avg at L;unfold kernel phi;dsimp only;rw [integral_const_mul,mul_div_assoc,L];ring_nf
#print axioms schwinger
end AdS5CFT4.Localization.InstantonSchwinger
