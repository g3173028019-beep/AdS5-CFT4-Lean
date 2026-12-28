import AdS5CFT4.Localization.OneBoxMassPartial
import AdS5CFT4.Localization.OneBoxCollision

/-! Genuine near-zero-mass real integral for the complete one-box
colour coefficient. Its collision singularities cancel already in
the **sum**, prior to the Gaussian Weyl integration. -/
noncomputable section
open MeasureTheory Finset Polynomial Real Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.OneBox

def lorentz (b u : ℝ) : ℝ := (1+(u-b)^2)⁻¹
def mc (m : ℝ) : ℝ := 1+m^2
def massFactor (b m u : ℝ) : ℝ := 1-mc m*lorentz b u
def massKernel {N : ℕ} (a : Fin N→ℝ) (m u : ℝ) : ℝ :=
  1-∏ i : Fin N,massFactor (a i) m u

theorem mass_real_rational {N : ℕ} (a : Fin N→ℝ) (m u : ℝ) :
    (massNumerator a m).eval (u:ℂ)/(Lagrange.nodal univ (pole a)).eval (u:ℂ) = (massKernel a m u:ℂ) := by
  have D:(∏i:Fin N,((1+(u-a i)^2:ℝ):ℂ))≠0:=by
    apply prod_ne_zero_iff.mpr;intro i _;exact_mod_cast (show 1+(u-a i)^2≠0 by positivity)
  rw [massNumerator,eval_sub,common_denominator,sub_div,div_self D]
  simp only [eval_prod,massPoly,eval_sub,eval_pow,eval_X,eval_C]
  rw [←prod_div_distrib]
  unfold massKernel
  push_cast
  congr 1
  apply prod_congr rfl;intro i _
  unfold massFactor mc lorentz
  push_cast
  have G : (1+((u:ℂ)-(a i:ℂ))^2)≠0 := by exact_mod_cast (show 1+(u-a i)^2≠0 by positivity)
  field_simp [G] <;> ring

theorem mass_real_partial {N : ℕ} (a : Fin N→ℝ) (A : Function.Injective a) (m u : ℝ) :
    massKernel a m u = mc m * ∑ i : Fin N,
      ((massTerm a m i).re*lorentz (a i) u - (massTerm a m i).im*oddPole (a i) u) := by
  have H:=mass_partial a A m u
  rw [mass_real_rational,Fintype.sum_sum_type,←sum_add_distrib] at H
  have E:=congrArg Complex.re H
  rw [ofReal_re,Complex.re_sum] at E
  rw [Finset.mul_sum]
  exact E.trans (by
      apply sum_congr rfl;intro i _
      rw [massResidue_upper,massResidue_lower]
      simp only [pole]
      rw [show (u:ℂ)-((a i:ℂ)+I)=((u-a i:ℝ):ℂ)-I by push_cast;ring,
          show (u:ℂ)-((a i:ℂ)-I)=((u-a i:ℝ):ℂ)+I by push_cast;ring]
      have G : ((1+(m:ℂ)^2)*((2*I)⁻¹*star (massTerm a m i))/(((u-a i:ℝ):ℂ)-I) +
                 (1+(m:ℂ)^2)*((-(2*I))⁻¹*massTerm a m i)/(((u-a i:ℝ):ℂ)+I)) =
                (1+(m:ℂ)^2)*
                  (((2*I)⁻¹*star (massTerm a m i)/(((u-a i:ℝ):ℂ)-I))+
                   ((-(2*I))⁻¹*massTerm a m i/(((u-a i:ℝ):ℂ)+I))) := by ring
      rw [G,show 1+(m:ℂ)^2=(mc m:ℂ) by unfold mc;push_cast;rfl,Complex.re_ofReal_mul,
          pole_pair]
      rfl)

theorem lorentz_range (b u : ℝ) : 0≤lorentz b u ∧ lorentz b u≤1 := by
  unfold lorentz
  constructor
  · positivity
  · exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (u-b)])

theorem mc_range {m : ℝ} (M : |m|≤1) : 0≤mc m ∧ mc m≤2 := by
  unfold mc
  have H:=abs_le.mp M
  constructor
  · positivity
  · nlinarith [mul_nonneg (sub_nonneg.mpr H.2) (by linarith [H.1]:0≤1+m)]

theorem factor_le_one (b u : ℝ) {m : ℝ} (M : |m|≤1) : |massFactor b m u|≤1 := by
  unfold massFactor
  have C:=mc_range M
  have L:=lorentz_range b u
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul C.2 L.2 L.1 (show 0≤(2:ℝ) by norm_num)]
  · linarith [mul_nonneg C.1 L.1]

theorem mass_product_bound {N : ℕ} (a : Fin N→ℝ) (u : ℝ) {m : ℝ} (M : |m|≤1) (S : Finset (Fin N)) :
    |1-∏ i ∈ S,massFactor (a i) m u| ≤ mc m * ∑ i ∈ S,lorentz (a i) u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S I ih =>
    rw [prod_insert I,sum_insert I]
    rw [show 1-massFactor (a i) m u*(∏ j ∈ S,massFactor (a j) m u) =
        (1-massFactor (a i) m u)+massFactor (a i) m u*(1-∏ j ∈ S,massFactor (a j) m u) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,show 1-massFactor (a i) m u=mc m*lorentz (a i) u by unfold massFactor;ring,
        abs_of_nonneg (mul_nonneg (mc_range M).1 (lorentz_range _ _).1),mul_add]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) (factor_le_one (a i) u M)).trans ih)

theorem massKernel_bound {N : ℕ} (a : Fin N→ℝ) (u : ℝ) {m : ℝ} (M : |m|≤1) :
    |massKernel a m u|≤mc m*∑ i,lorentz (a i) u := mass_product_bound a u M univ

theorem massKernel_cont {N : ℕ} (a : Fin N→ℝ) (m : ℝ) :
    Continuous (massKernel a m) := by
  unfold massKernel
  refine continuous_const.sub (continuous_finsetProd (univ : Finset (Fin N)) ?_)
  intro i _
  unfold massFactor lorentz
  have H : Continuous (fun u : ℝ ↦ 1+(u-a i)^2) := by fun_prop
  exact continuous_const.sub (continuous_const.mul (H.inv₀ (fun u ↦ by positivity)))

theorem massKernel_integrable {N : ℕ} (a : Fin N→ℝ) {m : ℝ} (M : |m|≤1) :
    Integrable (massKernel a m) :=
  ((integrable_finsetSum _ (fun i _ ↦ lorentz_integrable (a i))).const_mul (mc m)).mono'
    (massKernel_cont a m).aestronglyMeasurable
    (Eventually.of_forall (fun u ↦ massKernel_bound a u M))

theorem mass_colour_integral {N : ℕ} (a : Fin N→ℝ) (A : Function.Injective a)
    {m : ℝ} (M : |m|≤1) :
    (∫ u : ℝ,massKernel a m u)=mc m*Real.pi*(colour a m).re := by
  have L:=intervalIntegral_tendsto_integral (massKernel_integrable a M) tendsto_neg_atTop_atBot tendsto_id
  have S:=tendsto_finsetSum (univ:Finset (Fin N)) (fun i _↦term_cutoff (a i) (massTerm a m i))
  have E:Tendsto (fun R:ℝ↦∫x:ℝ in -R..R,massKernel a m x) atTop
      (𝓝 (mc m*∑i:Fin N,(massTerm a m i).re*Real.pi)):=by
    apply (S.const_mul (mc m)).congr'
    filter_upwards with R
    simp_rw [mass_real_partial a A]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
    · rfl
    · intro i _
      exact ((lorentz_integrable (a i)).intervalIntegrable.const_mul _).sub
        (((odd_continuous (a i)).intervalIntegrable _ _).const_mul _)
  rw [tendsto_nhds_unique L E,colour,Complex.re_sum,←sum_mul]
  unfold massTerm
  ring

def regularMassCoefficient {N : ℕ} (a : Fin N→ℝ) (m : ℝ) : ℝ :=
  -(m^2)/(mc m*Real.pi) * ∫u:ℝ,massKernel a m u

theorem actual_mass_real {N : ℕ} (a : Fin N→ℝ) (A : Function.Injective a) {m : ℝ} (M : |m|≤1) :
    (EllipsoidInstantonSectors.coefficient a 1 1 (shifted m) 1).re = regularMassCoefficient a m := by
  rw [actual_oneBox a A,regularMassCoefficient,mass_colour_integral a A M]
  rw [show -(m:ℂ)^2=((-m^2:ℝ):ℂ) by push_cast;rfl,Complex.re_ofReal_mul]
  have H : mc m≠0 := by unfold mc;positivity
  field_simp [H,Real.pi_ne_zero] <;> ring

#print axioms mass_colour_integral
#print axioms actual_mass_real
end AdS5CFT4.Localization.OneBox
