import AdS5CFT4.Localization.WallCoulombGamma
import AdS5CFT4.SUSY.ComplexBetaGlue
/-! Actual four-Gamma integral for massless T[SU(2)] charge
p and −p. Reuse the previously kernel-proved pure Fourier–Beta
gluing (the complex-exponent theorem), with the real line
rescaled by −2π exactly. No large 4/3 physics closure is needed. -/
noncomputable section
open MeasureTheory Real
namespace AdS5CFT4.Localization.WallCoulomb
open AdS5CFT4.SUSY.BetaContour
open AdS4CFT3.MellinContactDoubleFourier

def a(p:ℕ):ℝ:=(p:ℝ)+1/2
def b:ℝ:=1/2

theorem gammaIntegral(p:ℕ):(∫σ:ℝ,gammaKernel p σ)=
    (2*π*(p.factorial:ℝ)^4/((2*p+1:ℕ).factorial:ℝ):ℝ):=by
  have A:0<a p:=by unfold a;positivity
  have B:0<b:=by norm_num [b]
  have G:=AdS5CFT4.SUSY.ComplexBeta.glue4 (A:=(a p:ℂ)) (C:=(a p:ℂ))
    (B:=b) (D:=b) (by simpa using A) B (by simpa using A) B 0
  simp only [phase,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,add_zero] at G
  change (∫x:ℝ,(Complex.Gamma ((a p:ℂ)+freq x)*Complex.Gamma ((b:ℂ)-freq x))*
    (Complex.Gamma ((a p:ℂ)+freq x)*Complex.Gamma ((b:ℂ)-freq x)))=
    (Complex.Gamma ((a p:ℂ)+b)*Complex.Gamma ((a p:ℂ)+b))*
      (∫t:ℝ,profile (a p) b t*profile b (a p) t) at G
  simp_rw [combine] at G
  rw [integral_profile (add_pos A B) (add_pos B A),←Complex.ofReal_add,
    Complex.Gamma_ofReal] at G
  have E(x:ℝ):(Complex.Gamma ((a p:ℂ)+freq x)*Complex.Gamma ((b:ℂ)-freq x))*
      (Complex.Gamma ((a p:ℂ)+freq x)*Complex.Gamma ((b:ℂ)-freq x))=gammaKernel p (-2*π*x):=by
    unfold a b freq gammaKernel
    push_cast
    rw [←sq]
  simp_rw [E] at G
  rw [Measure.integral_comp_mul_left,abs_inv,abs_of_neg (show -(2:ℝ)*π<0 by linarith [pi_pos]),
    neg_mul,neg_neg,Complex.real_smul] at G
  have K:a p+b=(p:ℝ)+1:=by unfold a b;ring
  rw [K,add_comm b (a p),K,show (p:ℝ)+1+(p+1)=((2*p+1:ℕ):ℝ)+1 by push_cast;ring] at G
  rw [Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial] at G
  push_cast at G ⊢
  have P:(2*(π:ℂ))≠0:=by exact mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)
  have F:(((2*p+1:ℕ).factorial):ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp [P,F,show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] at G ⊢
  linear_combination G

theorem actualIntegral(p:ℕ):(∫σ:ℝ,pureKernel p σ)=
    ((p.factorial:ℝ)^4/(2*π*((2*p+1:ℕ).factorial:ℝ)):ℝ):=by
  simp_rw [actual_kernel]
  rw [integral_div,gammaIntegral]
  push_cast
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  <;>ring

theorem actual_L1(p:ℕ):Integrable (pureKernel p):=by
  apply Integrable.of_integral_ne_zero
  rw [actualIntegral]
  exact Complex.ofReal_ne_zero.mpr (show 0<(p.factorial:ℝ)^4/(2*π*((2*p+1:ℕ).factorial:ℝ)) by positivity [Nat.factorial_pos p,Nat.factorial_pos (2*p+1)]).ne'

#print axioms gammaIntegral
#print axioms actualIntegral
#print axioms actual_L1
end AdS5CFT4.Localization.WallCoulomb
