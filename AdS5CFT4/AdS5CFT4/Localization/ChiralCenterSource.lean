import AdS5CFT4.Localization.MassShiftJet
import AdS5CFT4.Localization.MagneticPositivity
/-! # Trace fluctuation inside a neutral line insertion
The free centre Gaussian persists under any finite traceless Cartan source;
its second moment must be removed *inside* the Wilson/local correlator. -/
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped ENNReal Topology
noncomputable section
namespace AdS5CFT4.Localization.ChiralCenterSource
open MassLinear MassPairs MassShiftJet

def tilted {N} (h : cartan N) := (weylMeasure N).withDensity (fun x ↦ENNReal.ofReal (exp (lin h x)))
theorem readout {N} (h : cartan N) (f : cartan N→ℝ) :
    ∫x,f x ∂tilted h=∫x,exp (lin h x)*f x ∂weylMeasure N := by
  rw [tilted,integral_withDensity_eq_integral_toReal_smul (f:=fun x ↦ENNReal.ofReal (exp (lin h x)))
    (by unfold lin;fun_prop) (by simp)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul]
theorem readout_base {N} (h : cartan N) (f : cartan N→ℝ) :
    ∫x,f x ∂tilted h=∫x,f x*sourceWeight h x ∂gaussianCartan N := by
  rw [readout,integral_weylMeasure]
  simp only [sourceWeight,lin,Real.exp_sum];congr 1;funext x;ring

theorem m0 {N} (h : cartan N) : ∫_x,(1:ℝ) ∂tilted h=sourceIntegral h := by
  simp only [readout_base,one_mul,sourceIntegral]

theorem center_mgf {N} (h : cartan N) (neutral : ∑i,h i=0) :
    mgf (traceX (N:=N)) (tilted h) = fun s ↦g N s*sourceIntegral h := by
  funext s
  rw [mgf,readout]
  simp_rw [←exp_add]
  have E (x : cartan N) : lin h x+s*traceX x=lin (shift h s) x := (shift_lin _ _ _).symm
  simp_rw [E]
  have H := mgf_eq (shift h s) 1
  simp only [mgf,one_mul] at H
  rw [H]
  change sourceIntegral (fun i ↦h i+s)=_
  rw [sourceIntegral_common_shift,neutral];simp [g]

theorem tilt_expSet {N} (h b : cartan N) : integrableExpSet (lin b) (tilted h)=univ := by
  ext s
  simp only [integrableExpSet,mem_ofPred_eq,mem_univ,iff_true]
  apply Integrable.of_integral_ne_zero
  rw [readout]
  simp_rw [←exp_add]
  have E (x : cartan N) : lin h x+s*lin b x=lin (fun i ↦h i+s*b i) x := by
    simp only [lin,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  simp_rw [E]
  have H := mgf_eq (fun i ↦h i+s*b i) 1
  simp only [mgf,one_mul] at H
  rw [H];exact (MagneticPositivity.electric_positive _).ne'

theorem lin_int {N} (h b : cartan N) : Integrable (lin b) (tilted h) := by
  simpa using integrable_pow_of_mem_interior_integrableExpSet (X:=lin b) (μ:=tilted h)
    (by rw [tilt_expSet];simp) 1

theorem center_sq {N} (h : cartan N) (neutral : ∑i,h i=0) :
    ∫x,(traceX x)^2 ∂tilted h=(N:ℝ)*sourceIntegral h := by
  have allE : integrableExpSet (traceX (N:=N)) (tilted h)=univ := by
    ext s
    simp only [integrableExpSet,mem_ofPred_eq,mem_univ,iff_true]
    apply Integrable.of_integral_ne_zero
    change mgf _ _ s≠0
    rw [center_mgf h neutral]
    exact (mul_pos (exp_pos _) (MagneticPositivity.electric_positive h)).ne'
  have H := iteratedDeriv_mgf_zero (X:=traceX (N:=N)) (μ:=tilted h) (by rw [allE];simp) 2
  rw [center_mgf h neutral,iteratedDeriv_mul_const_field] at H
  simpa only [Pi.pow_apply,(gjets (N:ℝ)).2.2.1] using H.symm

theorem tilt_has_deriv {N} (b : cartan N) (t : ℝ) :
    HasDerivAt (fun z ↦ sourceIntegral (fun i ↦z*b i)) (∫x,lin b x ∂tilted (fun i ↦t*b i)) t := by
  have H := hasDerivAt_mgf (X:=lin b) (μ:=weylMeasure N) (t:=t) (by rw [expSet];simp)
  rw [show mgf (lin b) (weylMeasure N)=(fun z ↦sourceIntegral (fun i ↦z*b i)) from funext (mgf_eq b)] at H
  rw [readout]
  apply H.congr_deriv
  congr 1;funext x
  rw [show lin (fun i ↦t*b i) x=t*lin b x by simp only [lin,Finset.mul_sum,mul_assoc]];ring

#print axioms center_sq
#print axioms tilt_has_deriv
end AdS5CFT4.Localization.ChiralCenterSource

