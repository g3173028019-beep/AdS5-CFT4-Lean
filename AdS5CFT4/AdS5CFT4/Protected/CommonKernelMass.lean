import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Common Euclidean AdS source-kernel mass in any boundary dimension
Dimension-general lift of the actual Gaussian/Schwinger Fubini argument in the
archived 4/3 ScalarKernelMass, not a transfer of its 3d numerical coefficient.
Both n=3 and n=4 are specializations, with convergence δ>n/2. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten
open MeasureTheory Set Real
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def kernelShape (n : ℕ) (d : ℝ) (x : E n) := (1+‖x‖^2)^(-d)
def kernelMass (n : ℕ) (d : ℝ) := ∫ x : E n, kernelShape n d x
theorem kernelShape_integrable (n : ℕ) {d : ℝ} (h : (n:ℝ)/2<d) :
    Integrable (kernelShape n d) := by
  have hn : (Module.finrank ℝ (E n):ℝ) < 2*d := by simp [E];linarith
  have H := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (E n))) hn
  change Integrable (fun v : E n => (1+‖v‖^2)^(-d))
  rwa [show -(2*d)/2 = -d by ring] at H

theorem kernelMass_gamma (n : ℕ) {d : ℝ} (hd : ((n:ℝ)/2) < d) :
    kernelMass n d = Real.pi^(((n:ℝ)/2) : ℝ)*Real.Gamma (d-((n:ℝ)/2)) / Real.Gamma d := by
  let σ : Measure ℝ := volume.restrict (Ioi 0)
  let L := fun (v : (E n)) (t : ℝ) => t^(d-1) * Real.exp (-((1+‖v‖^2)*t))
  have hdp : 0 < d := lt_of_le_of_lt (by positivity : 0 ≤ (n:ℝ)/2) hd
  have hγ := Real.Gamma_pos_of_pos hdp
  have innerTime (v : (E n)) : (∫ t, L v t ∂σ) = kernelShape n d v * Real.Gamma d := by
    change (∫ t : ℝ in Ioi 0, t^(d-1)*Real.exp (-((1+‖v‖^2)*t))) = _
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hdp (by positivity)]
    simp only [kernelShape, one_div, Real.rpow_neg_eq_inv_rpow]
  have hmeas : AEStronglyMeasurable (Function.uncurry L) ((volume : Measure (E n)).prod σ) := by
    apply Measurable.aestronglyMeasurable
    change Measurable (fun (x : (E n) × ℝ) => x.2^(d-1) * Real.exp (-((1+‖x.1‖^2)*x.2)))
    fun_prop
  have hprod : Integrable (Function.uncurry L) ((volume : Measure (E n)).prod σ) := by
    apply (integrable_prod_iff hmeas).2
    constructor
    · exact Filter.Eventually.of_forall (fun v => Integrable.of_integral_ne_zero
        ((innerTime v) ▸ (mul_pos (Real.rpow_pos_of_pos (by positivity) _) hγ).ne'))
    · apply ((kernelShape_integrable n hd).mul_const (Real.Gamma d)).congr
      refine Filter.Eventually.of_forall (fun v => ?_)
      change kernelShape n d v * Real.Gamma d = ∫ t, ‖L v t‖ ∂σ
      rw [←innerTime]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      exact (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
        (Real.exp_pos _).le)).symm
  have hspace (t : ℝ) (ht : 0 < t) :
      (∫ v : (E n), L v t) = Real.pi^(((n:ℝ)/2) : ℝ)*(Real.exp (-t)*t^(d-((n:ℝ)/2)-1)) := by
    have hfin : Module.finrank ℝ (E n) = n := by simp [E]
    have hf : (fun v : (E n) => L v t) = fun v : (E n) => (t^(d-1)*Real.exp (-t)) * Real.exp (-t * ‖v‖^2) := by
      funext v
      change t^(d-1)*Real.exp (-((1+‖v‖^2)*t)) = _
      rw [show -((1+‖v‖^2)*t) = -t + (-t)*‖v‖^2 by ring, Real.exp_add]
      ring
    rw [hf, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht,
      hfin, Real.div_rpow Real.pi_pos.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    calc
      _ = Real.pi^(((n:ℝ)/2) : ℝ)*(Real.exp (-t)*(t^(d-1) * t^(-(((n:ℝ)/2)) :ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add ht, show d-1 + -(((n:ℝ)/2) : ℝ) = d-((n:ℝ)/2)-1 by ring]
  apply (eq_div_iff hγ.ne').2
  calc
    kernelMass n d * Real.Gamma d = ∫ v : (E n), ∫ t, L v t ∂σ := by
      simp_rw [innerTime]
      exact (integral_mul_const (Real.Gamma d) (kernelShape n d)).symm
    _ = ∫ t, ∫ v : (E n), L v t ∂volume ∂σ := integral_integral_swap hprod
    _ = ∫ t, Real.pi^(((n:ℝ)/2) : ℝ)*(Real.exp (-t)*t^(d-((n:ℝ)/2)-1)) ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      exact hspace t ht
    _ = _ := by
      rw [integral_const_mul, Real.Gamma_eq_integral (sub_pos.mpr hd)]


/-- The AdS₅ source prefactor for arbitrary real Δ>2. -/
theorem mass_four {d : ℝ} (hd : 2<d) :
    kernelMass 4 d = π^2/((d-1)*(d-2)) := by
  have H := kernelMass_gamma 4 (d:=d) (by norm_num;linarith)
  norm_num at H
  have g1 := Real.Gamma_add_one (show d-2≠0 by linarith)
  have g2 := Real.Gamma_add_one (show d-1≠0 by linarith)
  rw [show d-2+1=d-1 by ring] at g1
  rw [show d-1+1=d by ring] at g2
  rw [H,g2,g1]
  have hz := (Real.Gamma_pos_of_pos (show 0<d-2 by linarith)).ne'
  field_simp

end AdS5CFT4.Protected.Witten
#print axioms AdS5CFT4.Protected.Witten.kernelMass_gamma
#print axioms AdS5CFT4.Protected.Witten.mass_four
