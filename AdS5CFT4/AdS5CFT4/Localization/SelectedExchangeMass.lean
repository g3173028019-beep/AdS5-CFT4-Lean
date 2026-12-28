import AdS5CFT4.Localization.SelectedSpectralMass
/-! Actual arbitrary-filling exchange kernel has mass N, whereas
the direct two-color product has mass N². This gives a uniform
1/N error for every bounded joint planar test of the actual
correlated finite-rank selected density. -/
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace AdS5CFT4.Localization.SelectedJoint
def directDensity{N:ℕ}(ν:Fin N→ℕ)(p:ℝ×ℝ):ℝ:=kernel ν p.1 p.1*kernel ν p.2 p.2
def exchangeDensity{N:ℕ}(ν:Fin N→ℕ)(p:ℝ×ℝ):ℝ:=(kernel ν p.1 p.2)^2
lemma direct_int{N:ℕ}(ν:Fin N→ℕ):Integrable (directDensity ν) (stdGaussian.prod stdGaussian):=
  (kernel_diag_integrable ν).mul_prod (kernel_diag_integrable ν)
lemma direct_nonneg{N:ℕ}(ν:Fin N→ℕ)(p:ℝ×ℝ):0≤directDensity ν p:=mul_nonneg (kernel_diag_nonneg _ _) (kernel_diag_nonneg _ _)
lemma exchange_nonneg{N:ℕ}(ν:Fin N→ℕ)(p:ℝ×ℝ):0≤exchangeDensity ν p:=sq_nonneg _
lemma direct_total(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν):
    (∫p:ℝ×ℝ,directDensity ν p ∂stdGaussian.prod stdGaussian)=(n+2:ℝ)^2:=by
  unfold directDensity
  rw [integral_prod_mul (fun x↦kernel ν x x) (fun x↦kernel ν x x),one_mass n ν V,pow_two]
lemma pair_int{N:ℕ}(ν:Fin N→ℕ):Integrable (fun p:ℝ×ℝ↦pair ν p.1 p.2) (stdGaussian.prod stdGaussian):=by
  simpa only [one_mul] using pair_product_integrable ν _ (gap_admissible ν (fun _↦(1:ℝ)) measurable_const
    (by norm_num:0≤(1:ℝ)) (fun z↦by simp;positivity))
lemma pair_total(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν):
    (∫p:ℝ×ℝ,pair ν p.1 p.2 ∂stdGaussian.prod stdGaussian)=(n+2:ℝ)*(n+1):=by
  have F:=gap_admissible ν (fun _↦(1:ℝ)) measurable_const (by norm_num:0≤(1:ℝ)) (fun z↦by simp;positivity)
  have H:=observed_kernel n ν V _ F
  have G:=actual_gap n ν V (fun _↦(1:ℝ)) measurable_const (by norm_num:0≤(1:ℝ)) (fun z↦by simp;positivity)
  simp only [one_mul] at H G
  rw [←H,G,pair_mass n ν V]
lemma exchange_int{N:ℕ}(ν:Fin N→ℕ):Integrable (exchangeDensity ν) (stdGaussian.prod stdGaussian):=by
  apply ((direct_int ν).sub (pair_int ν)).congr
  exact Filter.Eventually.of_forall (fun p↦by unfold exchangeDensity directDensity pair;dsimp;ring)
lemma exchange_total(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν):
    (∫p:ℝ×ℝ,exchangeDensity ν p ∂stdGaussian.prod stdGaussian)=(n+2:ℝ):=by
  have E:(∫p:ℝ×ℝ,exchangeDensity ν p ∂stdGaussian.prod stdGaussian)=
      ∫p:ℝ×ℝ,directDensity ν p-pair ν p.1 p.2 ∂stdGaussian.prod stdGaussian:=by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p↦by unfold exchangeDensity directDensity pair;ring)
  rw [E,integral_sub (direct_int ν) (pair_int ν),direct_total n ν V,pair_total n ν V]
  ring
lemma weighted_int{N:ℕ}(ν:Fin N→ℕ)(f:ℝ×ℝ→ℝ)(M:Measurable f){C:ℝ}(C0:0≤C)
    (H:∀p,|f p|≤C)(W:ℝ×ℝ→ℝ)(I:Integrable W (stdGaussian.prod stdGaussian))(P:∀p,0≤W p):
    Integrable (fun p↦f p*W p) (stdGaussian.prod stdGaussian):=by
  apply (I.const_mul C).mono' (M.aestronglyMeasurable.mul I.aestronglyMeasurable)
  filter_upwards with p
  change ‖f p*W p‖≤C*W p
  rw [norm_eq_abs,abs_mul,abs_of_nonneg (P p)]
  exact mul_le_mul_of_nonneg_right (H p) (P p)
theorem exchange_small(n:ℕ)(ν:Fin (n+2)→ℕ)(V:Function.Injective ν)(f:ℝ×ℝ→ℝ)(M:Measurable f)
    {C:ℝ}(C0:0≤C)(H:∀p,|f p|≤C):
    |(∫p:ℝ×ℝ,f p*pair ν p.1 p.2 ∂stdGaussian.prod stdGaussian)/(n+2:ℝ)^2-
      (∫p:ℝ×ℝ,f p*directDensity ν p ∂stdGaussian.prod stdGaussian)/(n+2:ℝ)^2|≤C/(n+2:ℝ):=by
  have A:=weighted_int ν f M C0 H (directDensity ν) (direct_int ν) (direct_nonneg ν)
  have B:=weighted_int ν f M C0 H (exchangeDensity ν) (exchange_int ν) (exchange_nonneg ν)
  have E:(∫p:ℝ×ℝ,f p*pair ν p.1 p.2 ∂stdGaussian.prod stdGaussian)=
      (∫p:ℝ×ℝ,f p*directDensity ν p ∂stdGaussian.prod stdGaussian)-
        ∫p:ℝ×ℝ,f p*exchangeDensity ν p ∂stdGaussian.prod stdGaussian:=by
    rw [←integral_sub A B]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p↦by unfold pair directDensity exchangeDensity;ring)
  rw [E,show ∀a b:ℝ,(a-b)/(n+2:ℝ)^2-a/(n+2:ℝ)^2= -(b/(n+2:ℝ)^2) by intro a b;ring,
    abs_neg,abs_div,abs_of_nonneg (sq_nonneg (n+2:ℝ))]
  have Q:|∫p:ℝ×ℝ,f p*exchangeDensity ν p ∂stdGaussian.prod stdGaussian|≤C*(n+2:ℝ):=by
    apply abs_integral_le_integral_abs.trans
    have P:=integral_mono B.norm ((exchange_int ν).const_mul C) (fun p↦by
      rw [norm_eq_abs,abs_mul,abs_of_nonneg (exchange_nonneg ν p)]
      exact mul_le_mul_of_nonneg_right (H p) (exchange_nonneg ν p))
    rw [integral_const_mul,exchange_total n ν V] at P
    exact P
  apply (div_le_iff₀ (by positivity:(0:ℝ)<(n+2:ℝ)^2)).mpr
  convert Q using 1
  field_simp
#print axioms exchange_total
#print axioms exchange_small
end AdS5CFT4.Localization.SelectedJoint
