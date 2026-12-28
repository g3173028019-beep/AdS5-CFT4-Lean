import AdS5CFT4.Localization.SphereYMHeatSchwartz
import Mathlib.Analysis.Complex.RealDeriv

/-! Every true polynomial-Gaussian Fourier factor has the universal
dual Gaussian exp(−π² k²/A), times a finite polynomial. The proof
uses genuine Schwartz Fourier differentiation and actual integrability. -/
noncomputable section
open Polynomial MeasureTheory Real Complex
open scoped FourierTransform SchwartzMap
namespace AdS5CFT4.Localization.SphereYMHeat

def fluxA (A : ℝ) : ℝ := π^2/A

theorem gaussian_fourier {A : ℝ} (hA : 0<A) (x : ℝ) :
    𝓕 (complexSchwartz hA 1) x =
      (1 / ((A/π:ℝ):ℂ)^(1/2:ℂ))* (Real.exp (-(fluxA A)*x^2):ℂ) := by
  have B : 0<((A/π:ℝ):ℂ).re := by simp; positivity
  have H := congrFun (fourier_gaussian_pi B) x
  have E : (complexSchwartz hA 1 : ℝ→ℂ) =
    fun y : ℝ ↦ Complex.exp (-π*((A/π:ℝ):ℂ)*(y:ℂ)^2) := by
    funext y
    simp only [complex_apply,polyHeat,eval_one,one_mul,ofReal_exp]
    congr 1
    push_cast
    field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  rw [SchwartzMap.fourier_coe,E,H]
  rw [ofReal_exp,fluxA]
  congr 2
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero, show (A:ℂ)≠0 by exact_mod_cast hA.ne'] <;> ring

theorem derivative_fourier_X {A : ℝ} (hA : 0<A) (p : ℝ[X]) :
    deriv ((𝓕 (complexSchwartz hA p) : 𝓢(ℝ,ℂ)) : ℝ→ℂ) =
      fun x ↦ (-2*π*I:ℂ)*𝓕 (complexSchwartz hA (X*p)) x := by
  let f := complexSchwartz hA p
  let g := complexSchwartz hA (X*p)
  have I₁ : Integrable (fun x : ℝ ↦ x • f x) := by
    apply (g.integrable (μ:=volume)).congr
    filter_upwards with x
    simp [f,g,complex_apply,polyHeat,eval_mul,ofReal_mul,Complex.real_smul]
    ring
  have E : (fun x : ℝ ↦ (-2*π*I*(x:ℂ)) • f x) = ((-2*π*I:ℂ) • g : 𝓢(ℝ,ℂ)) := by
    funext x
    simp [f,g,complex_apply,polyHeat,eval_mul,ofReal_mul,smul_eq_mul]
    ring
  change deriv ((𝓕 f : 𝓢(ℝ,ℂ)) : ℝ→ℂ)=_
  rw [SchwartzMap.fourier_coe,Real.deriv_fourier f.integrable I₁,E,←SchwartzMap.fourier_coe,FourierTransform.fourier_smul]
  rfl

def derivativeFluxPoly (A : ℝ) (q : ℂ[X]) : ℂ[X] :=
    C ((-2*π*I:ℂ)⁻¹)*(q.derivative - C ((2*fluxA A:ℝ):ℂ)*X*q)

theorem fluxPoly_deriv (A : ℝ) (q : ℂ[X]) (x : ℝ) :
    deriv (fun x : ℝ ↦ q.eval (x:ℂ)*(Real.exp (-(fluxA A)*x^2):ℂ)) x =
      (q.derivative.eval (x:ℂ) - ((2*fluxA A:ℝ):ℂ)*(x:ℂ)*q.eval (x:ℂ)) *
        (Real.exp (-(fluxA A)*x^2):ℂ) := by
  have Q := (q.hasDerivAt (x:ℂ)).comp_ofReal
  have E := (((hasDerivAt_id' x).pow 2).const_mul (-fluxA A)).exp.ofReal_comp
  have H := (Q.mul E).deriv
  convert H using 1
  simp only [ofReal_mul,ofReal_neg,ofReal_pow,ofReal_ofNat,ofReal_one,Pi.pow_apply]
  norm_num
  ring

theorem flux_poly_monomial {A : ℝ} (hA : 0<A) (n : ℕ) :
    ∃ q : ℂ[X], ∀ x : ℝ,
      𝓕 (complexSchwartz hA (X^n)) x = q.eval (x:ℂ) * (Real.exp (-(fluxA A)*x^2):ℂ) := by
  induction n with
  | zero =>
    refine ⟨C (1 / ((A/π:ℝ):ℂ)^(1/2:ℂ)),fun x ↦ ?_⟩
    simpa only [pow_zero,eval_C] using gaussian_fourier hA x
  | succ n ih =>
    obtain ⟨q,H⟩ := ih
    refine ⟨derivativeFluxPoly A q,fun x ↦ ?_⟩
    have F := congrFun (derivative_fourier_X hA (X^n)) x
    rw [show ((𝓕 (complexSchwartz hA (X^n)) : 𝓢(ℝ,ℂ)) : ℝ→ℂ)=_ from funext H,fluxPoly_deriv] at F
    rw [pow_succ' X n]
    have C : (-2*π*I:ℂ)≠0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)) I_ne_zero
    simp only [derivativeFluxPoly,eval_mul,eval_C,eval_sub,eval_X]
    apply (mul_left_cancel₀ C)
    rw [←F]
    field_simp [C]

theorem flux_polynomial {A : ℝ} (hA : 0<A) (p : ℝ[X]) :
    ∃ q : ℂ[X], ∀ x : ℝ,
      𝓕 (complexSchwartz hA p) x = q.eval (x:ℂ) * (Real.exp (-(fluxA A)*x^2):ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q,Hq⟩:=hp
    obtain ⟨s,Hs⟩:=hr
    refine ⟨q+s,fun x ↦ ?_⟩
    have E : complexSchwartz hA (p+r)=complexSchwartz hA p+complexSchwartz hA r := by
      ext y; simp [complex_apply,polyHeat,eval_add,add_mul]
    rw [E,FourierTransform.fourier_add,SchwartzMap.add_apply,Hq,Hs,eval_add,add_mul]
  | monomial n c =>
    obtain ⟨q,H⟩:=flux_poly_monomial hA n
    refine ⟨C (c:ℂ)*q,fun x ↦ ?_⟩
    have E : complexSchwartz hA (monomial n c) = (c:ℂ) • complexSchwartz hA (X^n) := by
      ext y; simp [complex_apply,polyHeat,eval_monomial,eval_pow,ofReal_mul,ofReal_pow,mul_assoc]
    rw [E,FourierTransform.fourier_smul,SchwartzMap.smul_apply,H,eval_mul,eval_C,smul_eq_mul,mul_assoc]

#print axioms flux_polynomial
end AdS5CFT4.Localization.SphereYMHeat
