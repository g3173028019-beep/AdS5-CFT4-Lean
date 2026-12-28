import AdS5CFT4.Localization.WallCoulombShift
/-! The exact physical two-hyper S³ weight and the actual
charge-return polynomial are rewritten as four Gamma factors by
reflection and integer recurrence. No contour displacement of
the original real integration cycle is assumed. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.WallCoulomb
open WallHiggs (h)

theorem rising_gamma(p:ℕ)(z:ℂ)(Z:0≤z.re):
    Complex.Gamma (z+1/2+(p:ℂ))=rise p z*Complex.Gamma (z+1/2):=by
  induction p generalizing z with
  | zero=>simp [rise]
  | succ p IH=>
    rw [show z+1/2+(p+1:ℕ)=z+1+1/2+(p:ℂ) by push_cast;ring,
      IH (z+1) (by simp [Complex.add_re];linarith),rise]
    rw [show z+1+1/2=z+1/2+1 by ring,Complex.Gamma_add_one _ (by
      intro E;have H:=congrArg Complex.re E;simp [Complex.add_re,Complex.div_re] at H;linarith)]
    ring

def basepair(σ:ℝ):ℂ:=Complex.Gamma (1/2+(σ:ℂ)*Complex.I)*
  Complex.Gamma (1/2-(σ:ℂ)*Complex.I)

theorem reflect_weight(σ:ℝ):basepair σ=2*(π:ℂ)*(h σ:ℂ):=by
  have R:=Complex.Gamma_mul_Gamma_one_sub (1/2+(σ:ℂ)*Complex.I)
  rw [show 1-(1/2+(σ:ℂ)*Complex.I)=1/2-(σ:ℂ)*Complex.I by ring,
    show (π:ℂ)*(1/2+(σ:ℂ)*Complex.I)=π/2+((π*σ:ℝ):ℂ)*Complex.I by push_cast;ring,
    Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,
    Complex.cos_mul_I,one_mul,zero_mul,add_zero,←Complex.ofReal_cosh] at R
  unfold basepair h
  rw [R]
  push_cast
  ring

def pureKernel(p:ℕ)(σ:ℝ):ℂ:=(h σ:ℂ)^2*(rise p ((σ:ℂ)*Complex.I))^2
def gammaKernel(p:ℕ)(σ:ℝ):ℂ:=
  (Complex.Gamma ((p:ℂ)+1/2+(σ:ℂ)*Complex.I)*
   Complex.Gamma (1/2-(σ:ℂ)*Complex.I))^2

theorem actual_kernel(p:ℕ)(σ:ℝ):pureKernel p σ=gammaKernel p σ/(4*(π:ℂ)^2):=by
  have G:=rising_gamma p ((σ:ℂ)*Complex.I) (by simp [Complex.mul_re])
  rw [show (σ:ℂ)*Complex.I+1/2+(p:ℂ)=(p:ℂ)+1/2+(σ:ℂ)*Complex.I by ring] at G
  unfold gammaKernel pureKernel
  rw [G, mul_assoc,show (σ:ℂ)*Complex.I+1/2=1/2+(σ:ℂ)*Complex.I by ring,
    ←basepair,reflect_weight]
  field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
  <;>ring

#print axioms rising_gamma
#print axioms reflect_weight
#print axioms actual_kernel
end AdS5CFT4.Localization.WallCoulomb
