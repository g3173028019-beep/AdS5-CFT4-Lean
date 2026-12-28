import AdS5CFT4.Localization.MagneticChiralChargeTwoMeasure
import AdS5CFT4.Localization.WilsonChiralFinite
/-! Bind the actual SU(2) centered charge-two north-pole insertion
to the previously independently normalized SU(2) electric
Wilson/charge-two mixed observable. The dual magnetic line belongs
to the appropriate SO(3) global form. The exact pole modular phase
uses the originally specified north-pole convention. -/
open Finset MeasureTheory Real UpperHalfPlane
open scoped BigOperators UpperHalfPlane MatrixGroups ENNReal
noncomputable section
namespace AdS5CFT4.Localization.MagneticChiral
open MinusculeMagnet

theorem quadraticElectric_L1(b:cartan 2):
    Integrable (fun x↦exp (∑i,b i*x i)*(ChiralQuadratic.Q x-3)) (weylMeasure 2):=by
  have M:Measurable (weylWeight (N:=2)):=by
    simp_rw [show (weylWeight:cartan 2→ℝ)=fun x↦(∏i:Fin 2,∏j∈Ioi i,(x j-x i))^2 from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul' (f:=fun x:cartan 2↦ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp M) (ae_of_all _ (fun _↦ENNReal.ofReal_lt_top))]
  have I:Integrable (fun x:cartan 2↦(1/2:ℝ)*(exp (∑i,b i*x i)*(ChiralSlater.S (ChiralSlater.wave rowOcc) x*ChiralSlater.S (ChiralSlater.ground 2) x)))
      (gaussianCartan 2):=(electric_source_L1 rowOcc (vacOcc 2) b).const_mul _
  have J:Integrable (fun x:cartan 2↦(3/2:ℝ)*(exp (∑i,b i*x i)*(ChiralSlater.S (ChiralSlater.wave columnOcc) x*ChiralSlater.S (ChiralSlater.ground 2) x)))
      (gaussianCartan 2):=(electric_source_L1 columnOcc (vacOcc 2) b).const_mul _
  apply (I.sub J).congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _),smul_eq_mul,electric_quadratic_density]
  rfl

lemma tracefree_source(j:Fin 2)(t:ℝ)(x:cartan 2):
    (∑i,t*WilsonChiralFinite.b j i*x i)=t*traceFree x j:=by
  have Q:=WilsonChiralFinite.lin_b j x
  unfold MassLinear.lin at Q
  simp_rw [mul_assoc t]
  rw [←mul_sum,Q]
lemma d_two:ChiralQuadratic.d 2=3:=by norm_num [ChiralQuadratic.d]
lemma electric_normal(j:Fin 2)(t:ℝ):
    quadraticElectric (fun i↦t*WilsonChiralFinite.b j i)=
      sqrt 6 * ∫x,ChiralQuadratic.normal 2 x*exp (t*traceFree x j) ∂weylMeasure 2:=by
  unfold quadraticElectric
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [tracefree_source,ChiralQuadratic.normal,d_two,show (2:ℝ)*3=6 by norm_num]
  field_simp [(sqrt_pos.2 (by norm_num:0<(6:ℝ))).ne']

def magneticSU(τ:ℍ):ℂ:=
  (∑j:Fin 2,quadraticMag (WilsonChiralFinite.b j) (z τ))/
    ((2*partition 2*sqrt 6:ℝ):ℂ)
theorem actual_SU(τ:ℍ):
    magneticSU τ=(z τ/(‖z τ‖:ℂ))^2*
      (WilsonChiralFinite.mixed 2 (sqrt (π/(ModularGroup.S • τ).im)):ℂ):=by
  unfold magneticSU WilsonChiralFinite.mixed
  simp_rw [quadratic_phase _ (z τ) (z_nonzero τ)]
  rw [←mul_sum,←Complex.ofReal_sum,S_strength]
  simp_rw [electric_normal]
  rw [←mul_sum,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div]
  have P:((partition 2:ℝ):ℂ)≠0:=by exact_mod_cast (partition_pos 2).ne'
  have D:((sqrt 6:ℝ):ℂ)≠0:=by exact_mod_cast (sqrt_pos.2 (by norm_num:0<(6:ℝ))).ne'
  push_cast
  field_simp [P,D]
#print axioms quadraticElectric_L1
#print axioms actual_SU
end AdS5CFT4.Localization.MagneticChiral
