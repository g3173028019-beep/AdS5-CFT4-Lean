import AdS5CFT4.Localization.SurfaceWilsonCenterPhase
import AdS5CFT4.Localization.MagneticChiralGaussian

/-! Exact Fourier center factor on the literal positive-width Lebesgue
heat integral. The only change of variable is a real positive dilation.
Both the unmarked and marked surface integrals have the same common
β Gaussian suppression, hence it cancels in the normalized ratio. -/
noncomputable section
open MeasureTheory Finset Matrix Real Complex ProbabilityTheory
open scoped NNReal
namespace AdS5CFT4.Localization.SurfaceWilson
open SphereYMHeat AnnularCenter

def heatPhase {N : ℕ} (w : ℝ) (x : cartan N) : ℂ :=
  phaseAtom w (∑i,x i)

def phasedHeat {N : ℕ} (A w : ℝ) (r s : cartan N) : ℂ :=
  ∫x, heatPhase w x * (heatKernel A r s x:ℂ)

theorem phasedHeat_i {N : ℕ} {A : ℝ} (H : 0<A) (w : ℝ) (r s : cartan N) :
    Integrable (fun x ↦ heatPhase w x*(heatKernel A r s x:ℂ)) := by
  apply (kernel_integrable H r s).bdd_mul (c:=1)
      (f:=heatPhase w) (by apply Measurable.aestronglyMeasurable;unfold heatPhase phaseAtom;fun_prop)
  exact Filter.Eventually.of_forall fun x ↦ le_of_eq (phaseAtom_norm _ _)

theorem phase_center {N : ℕ} (H : 0<N) (w : ℝ) (x : cartan N) :
    heatPhase w x=phaseAtom (w*Real.sqrt (N:ℝ)) (center x) := by
  unfold heatPhase phaseAtom
  rw [center_read]
  have Q : Real.sqrt (N:ℝ)≠0 := by positivity
  congr 2
  field_simp

theorem den_heat {N : ℕ} (x : cartan N) :
    volumeFactor^N*CartanCameronMartin.den x = ∏i,Real.exp (-unitTime*(x i)^2) := by
  unfold CartanCameronMartin.den
  rw [show volumeFactor^N=∏ _ : Fin N,volumeFactor by simp]
  rw [←Finset.prod_mul_distrib]
  apply prod_congr rfl;intro i _
  simp only [ProbabilityTheory.gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,unitTime,volumeFactor]
  field_simp [show Real.sqrt (2*Real.pi)≠0 by positivity]

theorem volume_phase_unit {N : ℕ} (H : 0<N) (w : ℝ) (r s : cartan N) :
    phasedHeat unitTime w r s = (volumeFactor^N:ℂ) * phasedUnit w r s := by
  rw [phasedHeat,phasedUnit,MagneticChiral.gaussian_lebesgue,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_center H]
  simp only [heatKernel,unitWeight,ofReal_mul,ofReal_prod,Complex.real_smul]
  have E := congrArg Complex.ofReal (den_heat x)
  simp only [ofReal_mul,ofReal_pow,ofReal_prod] at E
  linear_combination -(phaseAtom (w*Real.sqrt (N:ℝ)) (center x) *
          ((Matrix.vandermonde (fun i ↦ x i+r i)).det:ℂ)*
          ((Matrix.vandermonde (fun i ↦ x i+s i)).det:ℂ))*E

theorem heatPhase_dilate {N : ℕ} (d w : ℝ) (x : cartan N) :
    heatPhase w (d⁻¹ • x)=heatPhase (w*d⁻¹) x := by
  unfold heatPhase phaseAtom
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sum]
  congr 2
  ring

theorem heat_phase_read {N : ℕ} (hN : 0<N) {A : ℝ} (H : 0<A) (w : ℝ) (r s : cartan N) :
    phasedHeat A w r s = Complex.exp (Complex.ofReal (-(w^2)*N/(4*A))) *
      (zeroIntegral A r s:ℂ) := by
  let d:=heatScale A
  have D:0<d:=heatScale_pos H
  have S:d^2=2*A:=heatScale_sq H
  have T:A*d⁻¹^2=unitTime:=by rw [inv_pow,S];unfold unitTime;field_simp <;> ring
  have V:=Measure.integral_comp_inv_smul_of_nonneg (volume:Measure (cartan N))
    (fun x ↦ heatPhase w x*(heatKernel A r s x:ℂ)) D.le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at V
  simp_rw [heatPhase_dilate,dilation_point D T r s,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,
    show ∀ x:cartan N, heatPhase (w*d⁻¹) x *((d:ℂ)⁻¹^(2*degSum N)* (heatKernel unitTime (d • r) (d • s) x:ℂ))=
      (d:ℂ)⁻¹^(2*degSum N)*(heatPhase (w*d⁻¹) x*(heatKernel unitTime (d • r) (d • s) x:ℂ)) by intro;ring,
    integral_const_mul,Complex.real_smul] at V
  rw [Complex.ofReal_pow] at V
  change (d:ℂ)⁻¹^(2*degSum N)*phasedHeat unitTime (w*d⁻¹) (d • r) (d • s) =
    (d:ℂ)^N*phasedHeat A w r s at V
  rw [volume_phase_unit hN,centerPhase_read hN] at V
  have W: -((w*d⁻¹)^2)*N/2=-(w^2)*N/(4*A):=by
    rw [mul_pow,inv_pow,S];field_simp;ring
  rw [W] at V
  apply mul_left_cancel₀ (show (d:ℂ)^N≠0 by exact pow_ne_zero _ (ofReal_ne_zero.mpr D.ne'))
  rw [←V,zero_rescale H,zeroPrefactor]
  change _=(d:ℂ)^N*(Complex.exp _ *
    (Complex.ofReal (d⁻¹^(2*degSum N)*volumeFactor^N/d^N*unitIntegral (d • r) (d • s))))
  push_cast
  field_simp [show (d:ℂ)≠0 by exact ofReal_ne_zero.mpr D.ne'] <;> ring

#print axioms phasedHeat_i
#print axioms heat_phase_read
end AdS5CFT4.Localization.SurfaceWilson
