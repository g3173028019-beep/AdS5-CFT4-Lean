import AdS5CFT4.Protected.HKLLGaussianMixed
import AdS5CFT4.Moduli.LLMGinibreRotation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Specialization of the measured common Gaussian linear-power
theorem to four physical real integration coordinates represented
by two complex Cartesian planes. Calibrate the pushed-forward
product Gaussian to actual Euclidean volume independently.
No previous S⁵ moment coefficient or ABJM physics is transferred. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open MeasureTheory Set Real Complex
open AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open scoped BigOperators ComplexConjugate NNReal ENNReal Classical
abbrev T:=Vec (Fin 2)
abbrev F:=Fin 2→ℂ
abbrev V4:=Fin 4→ℂ
lemma dim_real:Module.finrank ℝ T=4:=by
  rw [←Module.finrank_mul_finrank ℝ ℂ T,Complex.finrank_real_complex,finrank_euclideanSpace];simp
lemma joint_meas:Measurable (joint (ι:=Fin 2)):=by
  unfold joint;apply Finset.measurable_prod;intro i _
  exact AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.density_measurable.comp (measurable_pi_apply i)
set_option maxHeartbeats 600000 in
lemma haar_gaussian:(∫y:T,Real.exp (-‖y‖^2) ∂haar (Fin 2))=π^2:=by
  have P:(∫x:Fin 2→ℂ,(1:ℝ) ∂ensemble _)=1:=by simp
  rw [joint_density,integral_withDensity_eq_integral_smul joint_meas] at P
  have E(x:Fin 2→ℂ):joint x • (1:ℝ)=(π⁻¹)^2*Real.exp (-‖pack (Fin 2) x‖^2):=by
    rw [NNReal.smul_def,smul_eq_mul,mul_one,radial_joint,pack_norm,Fintype.card_fin]
  simp_rw [E] at P
  rw [integral_const_mul] at P
  have H:(∫x:Fin 2→ℂ,Real.exp (-‖pack (Fin 2) x‖^2))=∫x:T,Real.exp (-‖x‖^2) ∂haar (Fin 2):=by
    let g:T→ℝ:=fun x=>Real.exp (-‖x‖^2)
    change (∫x:Fin 2→ℂ,g (pack (Fin 2) x))=∫x:T,g x ∂haar (Fin 2)
    exact (pack_preserves (Fin 2)).integral_comp' g
  rw [H] at P
  field_simp [Real.pi_ne_zero] at P
  nlinarith
lemma actual_haar:haar (Fin 2)=(volume:Measure T):=by
  let c:=Measure.addHaarScalarFactor (haar (Fin 2)) (volume:Measure T)
  have E:haar (Fin 2)=c • (volume:Measure T):=Measure.isAddLeftInvariant_eq_smul _ _
  have Q:=haar_gaussian
  have G:(∫x:T,Real.exp (-‖x‖^2))=π^2:=by
    have H:=GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=T) (b:=1) zero_lt_one
    rw [dim_real] at H
    norm_num at H
    exact H
  rw [E,integral_smul_nnreal_measure,G] at Q
  norm_num at Q
  have H:(c:ℝ)=1:=by
    apply (mul_right_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero))
    simpa [NNReal.smul_def,smul_eq_mul] using Q
  rw [E,show c=1 from NNReal.coe_injective (by simpa using H),one_smul]
def packedMixed(a b:F)(x:T):ℂ:=mixed a b (fun i=>x i)
def flatRaw(n:ℕ)(a b:F)(x:T):ℂ:=packedMixed a b x^n*(Real.exp (-‖x‖^2):ℝ)
lemma actual_flat_mixed(n:ℕ)(a b:F):
    (∫x:T,flatRaw n a b x)=(π:ℂ)^2*(∫x:Fin 2→ℂ,mixed a b x^n ∂ensemble _):=by
  have H:(∫x:Fin 2→ℂ,mixed a b x^n ∂ensemble _)=
      (π:ℂ)⁻¹^2*(∫x:T,flatRaw n a b x):=by
    rw [joint_density,integral_withDensity_eq_integral_smul joint_meas]
    have E(x:Fin 2→ℂ):joint x • mixed a b x^n=(π:ℂ)⁻¹^2*flatRaw n a b (pack (Fin 2) x):=by
      simp only [NNReal.smul_def,Complex.real_smul,radial_joint,Fintype.card_fin,pack_norm,flatRaw,packedMixed]
      push_cast
      change (π:ℂ)⁻¹^2*_*mixed a b x^n=(π:ℂ)⁻¹^2*(mixed a b x^n*_)
      ring
    simp_rw [E]
    rw [integral_const_mul]
    have J:(∫x:Fin 2→ℂ,flatRaw n a b (pack (Fin 2) x))=∫x:T,flatRaw n a b x ∂haar (Fin 2):=(pack_preserves (Fin 2)).integral_comp' _
    rw [J,actual_haar]
  rw [H];field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
theorem flat_even(m:ℕ)(a b:F):
    (∫x:T,flatRaw (2*m) a b x)=(π:ℂ)^2*((2*m).factorial:ℂ)/(m.factorial:ℂ)*
      AdS5CFT4.Protected.WickReal.Frame.pairing b a^m:=by
  rw [actual_flat_mixed,actual_even_mixed];ring
theorem flat_odd(m:ℕ)(a b:F):(∫x:T,flatRaw (2*m+1) a b x)=0:=by
  rw [actual_flat_mixed,actual_odd_mixed,mul_zero]
lemma packed_hom(a b:F)(x:T)(r:ℝ):
    packedMixed a b (r • x)=(r:ℂ)*packedMixed a b x:=by
  unfold packedMixed mixed field
  simp [PiLp.smul_apply,Complex.real_smul,mul_assoc,Finset.mul_sum,←map_sum,map_mul,Complex.conj_ofReal]
  ring
def xy(x:T):V4:=![(x 0).re,(x 0).im,(x 1).re,(x 1).im]
def bilinear(v w:V4):ℂ:=∑i:Fin 4,v i*w i
def left(v:V4):F:=![(v 0-I*v 1)/2,(v 2-I*v 3)/2]
def right(v:V4):F:=![conj ((v 0+I*v 1)/2),conj ((v 2+I*v 3)/2)]
lemma cartesian_read(v:V4)(x:T):packedMixed (left v) (right v) x=bilinear v (xy x):=by
  apply Complex.ext <;> simp [packedMixed,mixed,field,left,right,bilinear,xy,Fin.sum_univ_succ,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_ofNat] <;>ring
lemma complex_covariance(v:V4):
    AdS5CFT4.Protected.WickReal.Frame.pairing (right v) (left v)=bilinear v v/4:=by
  simp [AdS5CFT4.Protected.WickReal.Frame.pairing,left,right,bilinear,Fin.sum_univ_succ]
  ring_nf;simp only [Complex.I_sq];ring
#print axioms actual_haar
#print axioms actual_flat_mixed
#print axioms flat_even
#print axioms complex_covariance
end AdS5CFT4.Protected.HKLL
