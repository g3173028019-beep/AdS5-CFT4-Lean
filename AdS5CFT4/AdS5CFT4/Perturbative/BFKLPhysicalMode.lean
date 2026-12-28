import AdS5CFT4.Perturbative.BFKLCharacteristic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Every parent dipole, rather than an eigenvalue fitted at unit radius

Translate the origin to one physical Wilson line, rotate and dilate its
nonzero transverse displacement.  Haar measure contributes the full
two-dimensional Jacobian; Fourier phase shifts mix the real and imaginary
modes. The prefactor λ/(4π²) is the linearized SYM Wilson-line evolution
normalization, not an assumption about the spectral value. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real MeasureTheory
set_option linter.unusedSimpArgs false

def atPair (p:ℂ) (F:ℝ→ℝ) (z:ℂ) :=
  ‖p‖^2*(state F z+state F (p-z)-state F p)/(‖z‖^2*‖p-z‖^2)
def rotor (r:ℝ) (a:Circle) (z:ℂ):=r • rotation a z

theorem rotor_norm {r:ℝ} (R:0<r) (a:Circle) (z:ℂ):‖rotor r a z‖=r*‖z‖:=by
  rw [rotor,norm_smul,Real.norm_of_nonneg R.le,(rotation a).norm_map]
theorem sample {r:ℝ} (R:0<r) (a:Circle) (z:ℂ) (t w:ℝ):
    state (test t w) (rotor r a z)=r*state (test (t+w*log r) w) z:=by
  unfold state;rw [rotor_norm R];by_cases Z:z=0
  · simp [Z]
  · rw [log_mul R.ne' (norm_ne_zero_iff.mpr Z)];unfold test;rw [mul_add,←add_assoc];ring
theorem actual_parent {r:ℝ} (R:0<r) (a:Circle) (t w:ℝ) (z:ℂ):
    atPair (rotor r a 1) (test t w) (rotor r a z)=(1/r)*dipole (test (t+w*log r) w) z:=by
  have K:rotor r a 1-rotor r a z=rotor r a (1-z):=by simp [rotor,smul_sub];ring
  unfold atPair dipole;rw [K];simp only [rotor_norm R,sample R,norm_one,mul_one]
  by_cases Z:z=0
  · simp [Z]
  by_cases U:1-z=0
  · simp [U]
  field_simp [R.ne',norm_ne_zero_iff.mpr Z,norm_ne_zero_iff.mpr U]

theorem rotor_measure {r:ℝ} (R:0<r) (a:Circle) (F:ℂ→ℝ):
    (Integrable (fun z=>F (rotor r a z)) ↔ Integrable F) ∧
    (∫z:ℂ,F (rotor r a z))=(r^2)⁻¹*∫z:ℂ,F z:=by
  let E:=rotation a
  have P:MeasurableEmbedding E:=E.toMeasurableEquiv.measurableEmbedding
  have A:=E.measurePreserving.integrable_comp_emb P (g:=fun z:ℂ=>F (r • z))
  have B:=E.measurePreserving.integral_comp P (fun z:ℂ=>F (r • z))
  refine ⟨A.trans (integrable_comp_smul_iff volume F R.ne'),B.trans ?_⟩
  simpa only [Complex.finrank_real_complex,smul_eq_mul] using Measure.integral_comp_smul_of_nonneg volume F r (hR:=R.le)

theorem all_forward_sizes {p:ℂ} (P:p≠0) (t w:ℝ):
    Integrable (atPair p (test t w)) ∧
    (∫z:ℂ,atPair p (test t w) z)/(2*π)=coeff w*state (test t w) p:=by
  let r:=‖p‖;have R:0<r:=norm_pos_iff.mpr P
  let a:Circle:=⟨r⁻¹ • p,mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr R).le];exact inv_mul_cancel₀ R.ne')⟩
  have Q:rotor r a 1=p:=by change r • ((r⁻¹ • p)*1)=p;simp [smul_smul,R.ne']
  have U:=unit_action (t+w*log r) w
  have A:=rotor_measure R a (atPair p (test t w));rw [←Q] at A
  simp_rw [actual_parent R,integral_const_mul] at A
  refine ⟨Q ▸ A.1.mp (U.1.const_mul _),?_⟩
  have B:=(A.2);rw [Q] at B;change (1/r)*(∫z:ℂ,dipole (test (t+w*log r) w) z)=(r^2)⁻¹*∫z:ℂ,atPair p (test t w) z at B
  change _=coeff w*(r*cos (t+w*log r));field_simp [R.ne'] at B
  have T:=U.2;field_simp [pi_ne_zero] at T ⊢;linear_combination -B+r*T

def weakJ (lam ν:ℝ):=1+lam/(4*π^2)*coeff (2*ν)
theorem weak_intercept (lam:ℝ):weakJ lam 0=1+lam*log 2/π^2:=by
  simp [weakJ,(leading_intercept 0).2.mpr rfl];ring

end AdS5CFT4.Perturbative.Regge
#print axioms AdS5CFT4.Perturbative.Regge.all_forward_sizes
#print axioms AdS5CFT4.Perturbative.Regge.weak_intercept
