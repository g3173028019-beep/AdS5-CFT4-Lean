import AdS5CFT4.Localization.OneBoxMassRealKernel
import AdS5CFT4.Localization.OneBoxMeasured

/-! Finite mass-polynomial readout of the collision-safe real one-box
kernel. Every nonempty subset product is positive, with actual real
integral at most π independent of all Cartan coordinates. This is
strong enough for the unbounded Gaussian-Weyl massive measure. -/
noncomputable section
open Finset MeasureTheory Real Filter
namespace AdS5CFT4.Localization.OneBox

def nonemptySubsets (N : ℕ) : Finset (Finset (Fin N)) :=
  (univ : Finset (Fin N)).powerset.erase ∅

def subsetValue {N : ℕ} (a : Fin N→ℝ) (S : Finset (Fin N)) (u : ℝ) : ℝ :=
  ∏ i ∈ S,lorentz (a i) u

def subsetIntegral {N : ℕ} (a : Fin N→ℝ) (S : Finset (Fin N)) : ℝ :=
  ∫ u : ℝ, subsetValue a S u

theorem subset_bounds {N : ℕ} (a : Fin N→ℝ) (S : Finset (Fin N)) (u : ℝ) :
    0≤subsetValue a S u ∧ subsetValue a S u≤1 :=
  ⟨prod_nonneg (fun i _ ↦ (lorentz_range (a i) u).1),
     prod_le_one₀ (fun i _ ↦ (lorentz_range (a i) u).1) (fun i _ ↦ (lorentz_range (a i) u).2)⟩

theorem subset_one_bound {N : ℕ} (a : Fin N→ℝ) {S : Finset (Fin N)} {i : Fin N}
    (I : i ∈ S) (u : ℝ) : subsetValue a S u≤lorentz (a i) u := by
  rw [subsetValue,←mul_prod_erase _ _ I]
  exact mul_le_of_le_one_right (lorentz_range (a i) u).1 (subset_bounds a (S.erase i) u).2

theorem subset_joint_cont {N : ℕ} (S : Finset (Fin N)) :
    Continuous (fun p : cartan N × ℝ ↦ subsetValue p.1 S p.2) := by
  apply continuous_finsetProd (f := fun i : Fin N ↦ fun p : cartan N × ℝ ↦ lorentz (p.1 i) p.2)
  intro i _
  unfold lorentz
  have H : Continuous (fun p : cartan N×ℝ ↦ 1+(p.2-p.1 i)^2) := by fun_prop
  exact H.inv₀ (fun p ↦ by positivity)

theorem subset_joint_meas {N : ℕ} (S : Finset (Fin N)) :
    Measurable (fun a : cartan N ↦ subsetIntegral a S) :=
  (subset_joint_cont S).stronglyMeasurable.integral_prod_right.measurable

theorem subset_integrable {N : ℕ} (a : Fin N→ℝ) {S : Finset (Fin N)} (H : S.Nonempty) :
    Integrable (subsetValue a S) := by
  obtain ⟨i,I⟩:=H
  have C : Continuous (subsetValue a S) := by
    unfold subsetValue
    refine continuous_finsetProd S (fun j _ ↦ ?_)
    unfold lorentz
    have L : Continuous (fun u : ℝ ↦ 1+(u-a j)^2) := by fun_prop
    exact L.inv₀ (fun u ↦ by positivity)
  refine (lorentz_integrable (a i)).mono' C.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (subset_bounds a S u).1]
  exact subset_one_bound a I u

theorem subset_integral_bounds {N : ℕ} (a : Fin N→ℝ) {S : Finset (Fin N)} (H : S.Nonempty) :
    0≤subsetIntegral a S ∧ subsetIntegral a S≤Real.pi := by
  constructor
  · exact integral_nonneg (fun u ↦ (subset_bounds a S u).1)
  · obtain ⟨i,I⟩:=H
    unfold subsetIntegral
    rw [←lorentz_integral (a i)]
    exact integral_mono (subset_integrable a ⟨i,I⟩) (lorentz_integrable _) (subset_one_bound a I)

theorem chosen_nonempty {N : ℕ} {S : Finset (Fin N)} (H : S∈nonemptySubsets N) :
    S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp H).1

theorem massKernel_expand {N : ℕ} (a : Fin N→ℝ) (m u : ℝ) :
    massKernel a m u = ∑ S ∈ nonemptySubsets N,
      (-(-1:ℝ)^S.card) * (mc m)^S.card * subsetValue a S u := by
  unfold massKernel massFactor
  rw [Finset.prod_sub]
  simp only [prod_const_one,mul_one,prod_mul_distrib,prod_const]
  rw [←sum_erase_add _ _ (empty_mem_powerset _)]
  simp only [card_empty,pow_zero,prod_empty,mul_one,one_mul,sub_add_cancel_left,
    nonemptySubsets,subsetValue]
  rw [show 1-(∑ x ∈ univ.powerset.erase (∅ : Finset (Fin N)), (-1:ℝ)^x.card*(mc m^x.card*∏ i∈x,lorentz (a i) u)+1) = -(∑ x ∈ univ.powerset.erase (∅ : Finset (Fin N)), (-1:ℝ)^x.card*(mc m^x.card*∏ i∈x,lorentz (a i) u)) by ring,←sum_neg_distrib]
  apply sum_congr rfl;intro S _
  ring

theorem massKernel_integral_expand {N : ℕ} (a : Fin N→ℝ) (m : ℝ) :
    (∫ u:ℝ,massKernel a m u) = ∑ S ∈ nonemptySubsets N,
      (-(-1:ℝ)^S.card)*(mc m)^S.card*subsetIntegral a S := by
  simp_rw [massKernel_expand a m]
  rw [integral_finsetSum _ (fun S H ↦ (subset_integrable a (chosen_nonempty H)).const_mul _)]
  apply sum_congr rfl;intro S _
  rw [integral_const_mul]
  rfl

def subCoefficient {N : ℕ} (S : Finset (Fin N)) (m : ℝ) : ℝ :=
  -(-1:ℝ)^S.card*(mc m)^(S.card-1)/Real.pi

def regularColour {N : ℕ} (a : Fin N→ℝ) (m : ℝ) : ℝ :=
  ∑ S ∈ nonemptySubsets N,subCoefficient S m*subsetIntegral a S

theorem regular_mass_polynomial {N : ℕ} (a : Fin N→ℝ) (m : ℝ) :
    regularMassCoefficient a m = -m^2*regularColour a m := by
  rw [regularMassCoefficient,massKernel_integral_expand,regularColour,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl;intro S H
  have E : S.card≥1 := (chosen_nonempty H).card_pos
  have F : S.card=(S.card-1)+1 := by omega
  unfold subCoefficient
  have PC : (mc m)^S.card=(mc m)^(S.card-1)*mc m := by conv_lhs => rw [F]; rw [pow_succ]
  rw [PC]
  have M : mc m≠0 := by unfold mc; positivity
  field_simp [M,Real.pi_ne_zero] <;> ring

theorem regularColour_zero {N : ℕ} (a : Fin N→ℝ) :
    -2*regularColour a 0=regularHessian a := by
  have E : (fun u : ℝ ↦ massKernel a 0 u)=positiveKernel a := by
    funext u
    unfold massKernel positiveKernel
    congr 1
    apply prod_congr rfl;intro i _
    unfold massFactor mc lorentz profile
    field_simp <;> ring
  have H:=massKernel_integral_expand a 0
  rw [E] at H
  unfold regularColour regularHessian subCoefficient
  simp only [mc,zero_pow (by decide:2≠0),add_zero,one_pow,mul_one] at H ⊢
  rw [H,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl;intro S _
  ring

#print axioms subset_integral_bounds
#print axioms regular_mass_polynomial
#print axioms regularColour_zero
end AdS5CFT4.Localization.OneBox
