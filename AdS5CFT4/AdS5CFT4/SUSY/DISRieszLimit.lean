import AdS5CFT4.SUSY.DISRieszHeat
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual removal of the Schwinger lower cutoff at each nonzero
spacelike momentum. A reciprocal scale substitution proves absolute
integrability of the full transformed heat profile. The position
profile itself approaches the original Riesz power away from zero;
no unregulated L¹ Fourier claim is made. -/
noncomputable section
namespace AdS5CFT4.SUSY.DIS
open Real Complex MeasureTheory Set Filter
open scoped Topology

def reciprocalWeight(a c t:ℝ):ℝ:=t^(a-3)*Real.exp (-c/t)

lemma actual_reciprocal_image:(fun t:ℝ=>t⁻¹) '' Ioi (0:ℝ)=Ioi 0:=by
  ext y
  constructor
  · rintro ⟨x,X,rfl⟩
    change 0<x⁻¹
    exact inv_pos.mpr (show 0<x from X)
  · intro Y
    exact ⟨y⁻¹,show 0<y⁻¹ from inv_pos.mpr (show 0<y from Y),inv_inv y⟩

lemma actual_reciprocal_deriv(x:ℝ)(X:x∈Ioi (0:ℝ)):
    HasDerivWithinAt (fun t:ℝ=>t⁻¹) (-(x^2)⁻¹) (Ioi 0) x:=
  (hasDerivAt_inv X.ne').hasDerivWithinAt

lemma actual_reciprocal_pull(a c x:ℝ)(X:x∈Ioi (0:ℝ)):
    |-(x^2)⁻¹| • reciprocalWeight a c x⁻¹=x^(1-a)*Real.exp (-c*x):=by
  have H:0<x:=X
  unfold reciprocalWeight
  rw [abs_neg,abs_of_nonneg (by positivity :0≤(x^2)⁻¹),smul_eq_mul]
  rw [show (x^2)⁻¹=x^(-2:ℝ) by
    rw [rpow_neg H.le,show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast]]
  rw [inv_rpow H.le,←rpow_neg H.le,div_inv_eq_mul,←mul_assoc,←rpow_add H]
  congr 2
  ring

theorem actual_reciprocal_integrable(a c:ℝ)(A:a<2)(C:0<c):
    IntegrableOn (reciprocalWeight a c) (Ioi (0:ℝ)):=by
  rw [←actual_reciprocal_image,integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi actual_reciprocal_deriv inv_injective.injOn]
  have I:IntegrableOn (fun x:ℝ=>x^(1-a)*Real.exp (-c*x)) (Ioi (0:ℝ)):=by
    simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p:=1) (s:=1-a) (b:=c) (by linarith) zero_lt_one C
  exact I.congr ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx=>(actual_reciprocal_pull a c x hx).symm))

theorem actual_reciprocal_value(a c:ℝ)(A:a<2)(C:0<c):
    (∫t in Ioi (0:ℝ),reciprocalWeight a c t)=c^(a-2)*Real.Gamma (2-a):=by
  rw [←actual_reciprocal_image,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi actual_reciprocal_deriv inv_injective.injOn,
    setIntegral_congr_fun measurableSet_Ioi (actual_reciprocal_pull a c)]
  rw [show (fun x:ℝ=>x^(1-a)*Real.exp (-c*x))=(fun x=>x^(2-a-1)*Real.exp (-(c*x))) by
    funext x;rw [show (1-a:ℝ)=2-a-1 by ring];congr 2;ring]
  rw [integral_rpow_mul_exp_neg_mul_Ioi (by linarith :0<2-a) C]
  rw [div_rpow (by norm_num :0≤(1:ℝ)) C.le,one_rpow,one_div,←rpow_neg C.le]
  congr 2
  ring

lemma actual_Ioi_cutoff_limit(f:ℝ→ℝ)(I:IntegrableOn f (Ioi (0:ℝ)))(M:Measurable f):
    Tendsto (fun σ:ℝ=>∫t in Ioi σ,f t) (𝓝[>] (0:ℝ)) (𝓝 (∫t in Ioi (0:ℝ),f t)):=by
  have L:=tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=fun σ t:ℝ=>(Ioi σ).indicator f t) (f:=f)
    (fun t=>‖f t‖)
    (Eventually.of_forall fun σ=>(M.indicator measurableSet_Ioi).aestronglyMeasurable)
    (Eventually.of_forall fun σ=>ae_of_all _ fun t=>by
      by_cases H:t∈Ioi σ <;> simp [Set.indicator_apply,H])
    I.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have H:0<t:=ht
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT H] with σ hσ
      rw [Set.indicator_of_mem (show t∈Ioi σ from hσ.2)])
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have S:0<σ:=hσ
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [inter_eq_self_of_subset_left (Ioi_subset_Ioi S.le)]

theorem actual_schwinger_cut_profile_limit(a:ℝ)(A:0<a)(x:Q4)(X:x≠0):
    Tendsto (schwingerCutProfile a · x) (𝓝[>] (0:ℝ)) (𝓝 ((‖x‖^2)^(-a))) :=by
  have H:0<‖x‖^2:=sq_pos_of_pos (norm_pos_iff.mpr X)
  have I:IntegrableOn (fun t:ℝ=>t^(a-1)*Real.exp (-t*‖x‖^2)) (Ioi (0:ℝ)):=by
    have J:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=a-1) (b:=‖x‖^2) (by linarith) zero_lt_one H
    apply J.congr
    filter_upwards with t
    rw [rpow_one]
    ring_nf
  have L:=(actual_Ioi_cutoff_limit _ I (by fun_prop)).div_const (Real.Gamma a)
  have E:(∫t in Ioi (0:ℝ),t^(a-1)*Real.exp (-t*‖x‖^2))/Real.Gamma a=(‖x‖^2)^(-a):=by
    rw [show (fun t:ℝ=>t^(a-1)*Real.exp (-t*‖x‖^2))=(fun t=>t^(a-1)*Real.exp (-(‖x‖^2*t))) by funext t;ring_nf,
      integral_rpow_mul_exp_neg_mul_Ioi A H,div_rpow (by norm_num:0≤(1:ℝ)) H.le,one_rpow,one_div,←rpow_neg H.le]
    exact mul_div_cancel_right₀ _ (Gamma_pos_of_pos A).ne'
  rw [E] at L
  exact L

def scalarOPEFourier(a Q:ℝ):ℝ:=Real.pi^2*Real.Gamma (2-a)/Real.Gamma a*(Q/4)^(a-2)

theorem actual_schwinger_cut_fourier_limit(a:ℝ)(A:a<2)(q:Q4)(N:q≠0):
    Tendsto (schwingerCutFourier a · q) (𝓝[>] (0:ℝ)) (𝓝 (scalarOPEFourier a (‖q‖^2):ℂ)):=by
  have C:0<‖q‖^2/4:=div_pos (sq_pos_of_pos (norm_pos_iff.mpr N)) (by norm_num)
  have H:=actual_Ioi_cutoff_limit (reciprocalWeight a (‖q‖^2/4)) (actual_reciprocal_integrable a _ A C) (by unfold reciprocalWeight;fun_prop)
  rw [actual_reciprocal_value a _ A C] at H
  have J:=H.const_mul (Real.pi^2/Real.Gamma a)
  have K:=Complex.continuous_ofReal.continuousAt.tendsto.comp J
  have E:Real.pi^2/Real.Gamma a*((‖q‖^2/4)^(a-2)*Real.Gamma (2-a))=scalarOPEFourier a (‖q‖^2):=by
    unfold scalarOPEFourier;ring
  rw [E] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have S:0<σ:=hσ
  rw [actual_disCut_fourier A S q]
  have B:(∫t in Ioi σ,reciprocalWeight a (‖q‖^2/4) t)=∫t in Ioi σ,t^(a-3)*Real.exp (-‖q‖^2/(4*t)):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    unfold reciprocalWeight
    congr 2
    ring
  change ((Real.pi^2/Real.Gamma a*(∫t in Ioi σ,reciprocalWeight a (‖q‖^2/4) t):ℝ):ℂ)=_
  rw [B]

#print axioms actual_reciprocal_integrable
#print axioms actual_reciprocal_value
#print axioms actual_schwinger_cut_profile_limit
#print axioms actual_schwinger_cut_fourier_limit
end AdS5CFT4.SUSY.DIS
