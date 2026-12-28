import AdS5CFT4.Localization.SelectedHermiteGap
import AdS5CFT4.Localization.SelectedHermiteOnePoint
/-! Actual total mass of the selected finite Slater spectral
measures, from the original normalized ordered-pair and one-color
statistics, not a counting ansatz for the weighted gap density. -/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
open SelectedHermiteIntegral
lemma part_read{N:ℕ}(ν:Fin N→ℕ):part ν=∫x:cartan N,weight ν x ∂gaussianCartan N:=by
  simp [part,sourceI,sourceW]
lemma pair_mass(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν):
    (∫z:ℝ,(gapPoly ν).eval z ∂gaussianReal 0 2)=(n+2:ℝ)*(n+1):=by
  have H:=actual_gap n ν V (fun _↦(1:ℝ)) measurable_const (by norm_num:0≤(1:ℝ))
    (fun z↦by simp;positivity)
  simp only [one_mul] at H
  rw [←H]
  unfold observed
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  simp_rw [mul_comm (weight ν _) _,integral_const_mul,←part_read]
  field_simp [(part_positive ν V).ne']
  push_cast
  ring
lemma one_mass(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν):
    (∫z:ℝ,kernel ν z z ∂stdGaussian)=(n+2:ℝ):=by
  have H:=actual_one n ν V (fun _↦(1:ℝ)) measurable_const (by norm_num:0≤(1:ℝ))
    (fun z↦by simp;positivity)
  simp only [one_mul] at H
  rw [←H]
  unfold oneObserved
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  simp_rw [mul_comm (weight ν _) _,integral_const_mul,←part_read]
  field_simp [(part_positive ν V).ne']
  push_cast
  ring
lemma kernel_diag_integrable{N:ℕ}(ν:Fin N→ℕ):Integrable (fun x:ℝ↦kernel ν x x) stdGaussian:=by
  simp_rw [kernel,term_diag]
  exact integrable_finsetSum _ (fun i _↦orb_int ν i i)
lemma kernel_diag_nonneg{N:ℕ}(ν:Fin N→ℕ)(x:ℝ):0≤kernel ν x x:=by
  unfold kernel term
  apply sum_nonneg
  intro i _
  exact div_nonneg (mul_self_nonneg _) (by positivity)
lemma kernel_diag_meas{N:ℕ}(ν:Fin N→ℕ):Measurable (fun x:ℝ↦kernel ν x x):=by
  unfold kernel term
  fun_prop
lemma gap_density_integrable{N:ℕ}(ν:Fin N→ℕ):Integrable (fun z:ℝ↦(gapPoly ν).eval z) (gaussianReal 0 2):=by
  simpa only [one_mul] using actual_gap_int ν (fun _↦(1:ℝ)) measurable_const (by norm_num:0≤(1:ℝ))
    (fun z↦by simp;positivity)
#print axioms pair_mass
#print axioms one_mass
end AdS5CFT4.Localization.SelectedJoint
