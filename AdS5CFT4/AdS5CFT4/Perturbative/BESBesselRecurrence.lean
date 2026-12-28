import AdS5CFT4.Perturbative.BESBesselBounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Actual ordinary Bessel derivative and the selected classical period.
Here bessel1 x = J₁(2x) and bessel2 x = J₂(2x).
Differentiating the actual Poisson representation and applying the
already checked triple integration by parts gives
(j1Scaled)' = −2x*j2Scaled. This yields the exact leading strong
coefficient period without asymptotic Bessel series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set Filter
open scoped Interval Topology
set_option backward.isDefEq.respectTransparency false
theorem bessel1_raw_bound (x:ℝ):|bessel1 x|≤1:=by
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=π) (C:=1)
      (f:=fun θ=>cos θ*sin (2*x*cos θ)) (fun θ _=>by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (abs_cos_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num))
  unfold bessel1
  rw [abs_mul,abs_of_nonneg (by positivity),←Real.norm_eq_abs]
  calc _≤(1/π)*(1*|π-0|):=mul_le_mul_of_nonneg_left E (by positivity)
       _=1:=by rw [sub_zero,abs_of_pos pi_pos];field_simp
theorem bessel2_raw_bound (x:ℝ):|bessel2 x|≤1:=by
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=π) (C:=1)
      (f:=fun θ=>cos (2*θ)*cos (2*x*cos θ)) (fun θ _=>by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (abs_cos_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num))
  unfold bessel2
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity),←Real.norm_eq_abs]
  calc _≤(1/π)*(1*|π-0|):=mul_le_mul_of_nonneg_left E (by positivity)
       _=1:=by rw [sub_zero,abs_of_pos pi_pos];field_simp
def rawDerivative (x θ:ℝ):ℝ:= -(2*(sin θ)^2*cos θ*sin (2*x*cos θ))
theorem rawDerivative_bound (x θ:ℝ):‖rawDerivative x θ‖≤2:=by
  unfold rawDerivative
  rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),abs_pow]
  have A:|sin θ|^2≤1:=by nlinarith [abs_nonneg (sin θ),abs_sin_le_one θ,mul_le_mul_of_nonneg_left (abs_sin_le_one θ) (abs_nonneg (sin θ))]
  calc
    2*|sin θ|^2*|cos θ| *|sin (2*x*cos θ)|≤(2:ℝ)*1*1*1:=by
      gcongr <;>first | exact A | exact abs_cos_le_one θ | exact abs_sin_le_one _
    _=2:=by ring
theorem rawJ1_der (x:ℝ):HasDerivAt (rawJ 1) (∫θ in (0:ℝ)..π,rawDerivative x θ) x:=by
  let F:ℝ→ℝ→ℝ:=fun u θ=>sin θ^2*cos (2*u*cos θ)
  have FC (u:ℝ):Continuous (F u):=by unfold F;fun_prop
  have DC (u:ℝ):Continuous (rawDerivative u):=by unfold rawDerivative;fun_prop
  have E (u θ:ℝ):HasDerivAt (fun v=>F v θ) (rawDerivative u θ) u:=by
    unfold F rawDerivative
    have J:=((hasDerivAt_id' u).const_mul (2:ℝ)).mul_const (cos θ)
    convert J.cos.const_mul (sin θ^2) using 1 <;>ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a:=0) (b:=π) (μ:=volume)
    (F:=F) (F':=rawDerivative) (bound:=fun _=>2) univ_mem (.of_forall fun u=>(FC u).aestronglyMeasurable)
    ((FC x).intervalIntegrable _ _) (DC x).aestronglyMeasurable
    (ae_of_all _ fun θ _ u _=>rawDerivative_bound u θ) intervalIntegrable_const
    (ae_of_all _ fun θ _ u _=>E u θ)).2
theorem j1_der (x:ℝ):HasDerivAt j1Scaled (-(2*x*j2Scaled x)) x:=by
  have H:HasDerivAt j1Scaled ((2/π)*(∫θ in (0:ℝ)..π,rawDerivative x θ)) x:=(rawJ1_der x).const_mul _
  have E:(∫θ in (0:ℝ)..π,rawDerivative x θ)= -(4*x/3)*rawJ 2 x:=by
    have P:(fun θ=>rawDerivative x θ)=(fun θ=> (-2)*(sin θ^2*cos θ*sin (2*x*cos θ))):=by funext θ;unfold rawDerivative;ring
    rw [P,intervalIntegral.integral_const_mul]
    linear_combination (-2/3)*(triple_IBP x)
  rw [E] at H
  convert H using 1 <;>unfold j2Scaled <;>ring
def classicalDensity (x:ℝ):ℝ:=x*j1Scaled x*j2Scaled x
theorem classicalDensity_original {x:ℝ} (X:x≠0):classicalDensity x=bessel1 x*bessel2 x/x^2:=by
  rw [bessel1_poisson,bessel2_poisson]
  unfold classicalDensity
  field_simp <;>ring
theorem classicalDensity_cont:Continuous classicalDensity:=continuous_id.mul continuous_j1 |>.mul continuous_j2
theorem classicalDensity_L1:IntegrableOn classicalDensity (Ioi (0:ℝ)):=by
  have A:IntegrableOn classicalDensity (Ioc (0:ℝ) 1):=
    classicalDensity_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have B:IntegrableOn classicalDensity (Ioi (1:ℝ)):=by
    have E:IntegrableOn (fun x:ℝ=>x^(-2:ℝ)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    apply E.mono' classicalDensity_cont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have P:0<x:=lt_trans zero_lt_one X
    rw [Real.norm_eq_abs,classicalDensity_original P.ne',abs_div,abs_mul,abs_of_nonneg (sq_nonneg x),
      show x^(-2:ℝ)=1/x^2 by rw [Real.rpow_neg P.le,Real.rpow_two,one_div] ]
    exact div_le_div_of_nonneg_right ((mul_le_mul (bessel1_raw_bound x) (bessel2_raw_bound x) (abs_nonneg _) zero_le_one).trans (by norm_num)) (sq_nonneg _)
  have C:=A.union B
  have U:Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0:=by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor <;>intro H
    · rcases H with H|H
      · exact H.1
      · linarith
    · by_cases L:x≤1
      · exact Or.inl ⟨H,L⟩
      · exact Or.inr (lt_of_not_ge L)
  rwa [U] at C
theorem j1_infinity:Tendsto j1Scaled atTop (𝓝 0):=by
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero (𝕜:=ℝ))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x X
  rw [Real.norm_eq_abs]
  have E:=bessel1_raw_bound x
  rw [bessel1_poisson,abs_mul,abs_of_pos X] at E
  rw [←one_div]
  apply (le_div_iff₀ X).mpr
  nlinarith
theorem j1_at_zero:j1Scaled 0=1:=by
  unfold j1Scaled rawJ
  simp only [zero_mul,mul_zero,cos_zero,mul_one,sin2_period]
  field_simp
theorem classical_period:(∫x in Ioi (0:ℝ),classicalDensity x)=1/4:=by
  have P (x:ℝ):HasDerivAt (fun u=>j1Scaled u^2) ((-4)*classicalDensity x) x:=by
    convert (j1_der x).pow 2 using 1 <;>unfold classicalDensity <;>ring
  have T:Tendsto (fun u=>j1Scaled u^2) atTop (𝓝 0):=by simpa using j1_infinity.pow 2
  have E:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun x _=>P x) (classicalDensity_L1.const_mul (-4)) T
  rw [integral_const_mul,j1_at_zero] at E
  linarith
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.classical_period
