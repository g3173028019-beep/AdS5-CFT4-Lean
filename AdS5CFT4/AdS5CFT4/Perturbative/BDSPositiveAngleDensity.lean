import AdS5CFT4.Perturbative.BDSCircleAverage
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Genuine finite-coupling angle-averaged real positive density and
normalization. Translation invariance of the actual measure, Fubini
and a finite circle prove the mass, never a normalized ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real MeasureTheory Set Filter
open scoped Topology

def shift(g θ:ℝ):ℝ:=2*g*Real.cos θ
def average(g:ℝ)(f:ℝ→ℝ)(u:ℝ):ℝ:=(2*π)⁻¹*∫θ,f (u-shift g θ) ∂circleMeasure

theorem circle_mass:(circleMeasure Set.univ).toReal=2*π:=by
  simp [circleMeasure,Measure.restrict_apply,Real.volume_Ioc,pi_pos.le]

theorem shifted_product_L1 {f:ℝ→ℝ}(C:Continuous f)(I:Integrable f)(g:ℝ):
    Integrable (fun z:ℝ×ℝ=>f (z.2-shift g z.1)) (circleMeasure.prod volume):=by
  have A:Continuous (fun z:ℝ×ℝ=>f (z.2-shift g z.1)):=by unfold shift;fun_prop
  apply (integrable_prod_iff A.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun θ=>I.comp_sub_right (shift g θ)),?_⟩
  simp_rw [integral_sub_right_eq_self (fun u=>‖f u‖)]
  exact integrable_const _

theorem average_L1 {f:ℝ→ℝ}(C:Continuous f)(I:Integrable f)(g:ℝ):Integrable (average g f):=by
  exact ((shifted_product_L1 C I g).swap.integral_prod_left).const_mul _

theorem average_mass {f:ℝ→ℝ}(C:Continuous f)(I:Integrable f)(g:ℝ):
    (∫u,average g f u)=∫u,f u:=by
  unfold average
  have H:Integrable (Function.uncurry (fun u θ:ℝ=>f (u-shift g θ))) (volume.prod circleMeasure):=(shifted_product_L1 C I g).swap
  rw [integral_const_mul,integral_integral_swap H]
  simp_rw [integral_sub_right_eq_self f,integral_const]
  change (2*π)⁻¹*((circleMeasure Set.univ).toReal*(∫ u,f u))=_
  rw [circle_mass]
  field_simp

theorem average_nonneg {f:ℝ→ℝ}(F:∀u,0≤f u)(g u:ℝ):0≤average g f u:=by
  unfold average
  exact mul_nonneg (by positivity) (integral_nonneg (fun _=>F _))

theorem average_zero(f:ℝ→ℝ)(u:ℝ):average 0 f u=f u:=by
  unfold average shift
  simp only [mul_zero,zero_mul,sub_zero,integral_const]
  change (2*π)⁻¹*((circleMeasure Set.univ).toReal*f u)=_
  rw [circle_mass]
  field_simp

def halfProfile(u:ℝ):ℝ:=1/(2*cosh (π*u))
def bareDensity(g u:ℝ):ℝ:=average g halfProfile u

theorem halfProfile_cont:Continuous halfProfile:=by
  unfold halfProfile
  exact continuous_const.div ((continuous_cosh.comp (continuous_const.mul continuous_id)).const_mul 2) (fun u=>mul_ne_zero (by norm_num:(2:ℝ)≠0) (cosh_pos (π*u)).ne')

theorem halfProfile_primitive_jet(u:ℝ):
    HasDerivAt (fun u:ℝ=>arctan (exp (π*u))/π) (halfProfile u) u:=by
  have E:=((hasDerivAt_id u).const_mul π).exp
  have D:=(Real.hasDerivAt_arctan (exp (π*u))).comp u E
  have J:=D.div_const π
  convert J using 1
  · rfl
  · unfold halfProfile
    simp only [id_eq,mul_one]
    rw [cosh_eq,exp_neg]
    field_simp [pi_ne_zero,(exp_pos _).ne',show 1+(exp (π*u))^2≠0 by positivity]
    <;>ring

theorem halfProfile_even(u:ℝ):halfProfile (-u)=halfProfile u:=by unfold halfProfile;rw [mul_neg,cosh_neg]
theorem halfProfile_prim_limit:
    Tendsto (fun u:ℝ=>arctan (exp (π*u))/π) atTop (𝓝 (1/2)):=by
  have E:=tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos pi_pos).mpr tendsto_id)
  have A:=((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp E).div_const π
  have B:(π/2)/π=1/2:=by field_simp
  rw [B] at A
  exact A

theorem halfProfile_halfL1:IntegrableOn halfProfile (Ioi (0:ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _=>halfProfile_primitive_jet x)
    (fun x _=>by unfold halfProfile;positivity) halfProfile_prim_limit

theorem halfProfile_L1:Integrable halfProfile:=by
  have L:IntegrableOn (fun u:ℝ=>exp (π*u)) (Iic (0:ℝ)):=integrableOn_exp_mul_Iic pi_pos _
  have R:IntegrableOn halfProfile (Iic (0:ℝ)):=by
    apply L.mono' halfProfile_cont.aestronglyMeasurable
    apply ae_of_all;intro u
    unfold halfProfile
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),cosh_eq,exp_neg]
    field_simp [(exp_pos (π*u)).ne'] 
    nlinarith [sq_nonneg (exp (π*u))]
  have E:=halfProfile_halfL1.union R
  rw [Ioi_union_Iic,integrableOn_univ] at E
  exact E

theorem halfProfile_half_mass:(∫u in Ioi (0:ℝ),halfProfile u)=1/4:=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _=>halfProfile_primitive_jet x)
    (fun x _=>by unfold halfProfile;positivity) halfProfile_prim_limit]
  rw [mul_zero,exp_zero,arctan_one]
  field_simp <;>norm_num

theorem halfProfile_mass:(∫u:ℝ,halfProfile u)=1/2:=by
  rw [←integral_add_compl measurableSet_Ioi halfProfile_L1,compl_Ioi]
  have E:(∫u in Iic (0:ℝ),halfProfile u)=∫u in Ioi (0:ℝ),halfProfile u:=by
    simpa only [neg_zero,halfProfile_even] using (integral_comp_neg_Ioi 0 halfProfile).symm
  rw [E,halfProfile_half_mass]
  norm_num

theorem bareDensity_L1(g:ℝ):Integrable (bareDensity g):=average_L1 halfProfile_cont halfProfile_L1 g
theorem bareDensity_nonneg(g u:ℝ):0≤bareDensity g u:=average_nonneg (fun u=>by unfold halfProfile;positivity) g u
theorem bareDensity_zero(u:ℝ):bareDensity 0 u=halfProfile u:=average_zero _ _

theorem bareDensity_mass(g:ℝ):(∫u:ℝ,bareDensity g u)=1/2:=by
  unfold bareDensity
  rw [average_mass halfProfile_cont halfProfile_L1,halfProfile_mass]

#print axioms bareDensity_L1
#print axioms bareDensity_mass
#print axioms average_mass
end AdS5CFT4.Perturbative.BDSBare
