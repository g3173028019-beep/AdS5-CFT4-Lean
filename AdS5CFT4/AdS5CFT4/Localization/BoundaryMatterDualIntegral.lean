import AdS5CFT4.Localization.BoundaryMatterFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-! Exact electric/dual boundary scalar hemisphere integrals,
including the genuine absolutely integrable double real Fourier
measurement and its Gaussian normalization. No assumption of a
full interacting S-duality equivalence. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter
open AdS4CFT3.Oscillatory

def gauss(b x:ℝ):ℝ:=exp (-b*x^2)
theorem gauss_transform{b:ℝ}(B:0<b)(a:ℝ):
    (∫x:ℝ,char a (2*π*x)*(gauss b x:ℂ))=
      (sqrt (π/b)*gauss (π^2/b) a:ℝ):=by
  have E(x:ℝ):char a (2*π*x)*(gauss b x:ℂ)=Complex.exp (Complex.I*((2*π*a:ℝ):ℂ)*(x:ℂ))*Complex.exp (-(b:ℂ)*(x:ℂ)^2):=by
    unfold char gauss
    rw [Complex.ofReal_exp]
    push_cast
    congr 2 <;> ring
  simp_rw [E]
  rw [fourierIntegral_gaussian (b:=(b:ℂ)) (by simpa using B)]
  unfold gauss
  push_cast
  rw [←Complex.ofReal_div,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow (by positivity : 0≤π/b)]
  rw [←sqrt_eq_rpow]
  have J:-(2*(π:ℂ)*(a:ℂ))^2/(4*(b:ℂ))= -((π:ℂ)^2/(b:ℂ))*(a:ℂ)^2:=by
    field_simp [show (b:ℂ)≠0 by exact_mod_cast B.ne'] <;> ring
  rw [J]

def kernel(n:ℕ)(b:ℝ)(z:ℝ×ℝ):ℂ:=((hyperWeight n).w z.1:ℂ)*(gauss b z.2:ℂ)*char z.1 (2*π*z.2)
theorem kernel_L1{n:ℕ}(N:0<n){b:ℝ}(B:0<b):Integrable (kernel n b) (volume.prod volume):=by
  apply ((hyper_L1 N).mul_prod (integrable_exp_neg_mul_sq B)).mono'
  · apply Continuous.aestronglyMeasurable
    have C:Continuous (fun z:ℝ×ℝ↦((hyperWeight n).w z.1:ℂ)):=Complex.continuous_ofReal.comp ((hyperWeight n).cont.comp continuous_fst)
    unfold kernel gauss char
    exact (C.mul (by fun_prop)).mul (by fun_prop)
  · filter_upwards with z
    change ‖kernel n b z‖≤(hyperWeight n).w z.1*gauss b z.2
    unfold kernel gauss
    rw [norm_mul,norm_mul,char_norm,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos ((hyperWeight n).pos z.1),abs_of_pos (exp_pos _),mul_one]

theorem dual_partition{n:ℕ}(N:0<n){b:ℝ}(B:0<b):
    part (dualWeight n N) b=sqrt (π/b)*part (hyperWeight n) (π^2/b):=by
  apply Complex.ofReal_injective
  unfold part density
  rw [←integral_complex_ofReal,Complex.ofReal_mul,←integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  have I:Integrable (Function.uncurry (fun a x:ℝ↦((hyperWeight n).w a:ℂ)*(gauss b x:ℂ)*char a (2*π*x))) (volume.prod volume):=kernel_L1 N B
  have H:=integral_integral_swap I
  have E(a:ℝ): (∫x:ℝ,((hyperWeight n).w a:ℂ)*(gauss b x:ℂ)*char a (2*π*x))=
      ((hyperWeight n).w a:ℂ)*(sqrt (π/b)*gauss (π^2/b) a:ℝ):=by
    have J(x:ℝ):((hyperWeight n).w a:ℂ)*(gauss b x:ℂ)*char a (2*π*x)=((hyperWeight n).w a:ℂ)*(char a (2*π*x)*(gauss b x:ℂ)):=by ring
    simp_rw [J]
    rw [integral_const_mul,gauss_transform B]
  have G(x:ℝ): (∫a:ℝ,((hyperWeight n).w a:ℂ)*(gauss b x:ℂ)*char a (2*π*x))=
      (gauss b x:ℂ)*(gammaWeight n x:ℂ):=by
    have S(a:ℝ):char a (2*π*x)=char x (2*π*a):=by unfold char;congr 3;ring
    simp_rw [S,show ∀a:ℝ,((hyperWeight n).w a:ℂ)*(gauss b x:ℂ)*char x (2*π*a)=
      (gauss b x:ℂ)*(((hyperWeight n).w a:ℂ)*char x (2*π*a)) by intro;ring]
    rw [integral_const_mul,actual_transform N]
  simp_rw [E,G] at H
  change (∫x:ℝ,(gauss b x:ℂ)*(gammaWeight n x:ℂ))=
    (sqrt (π/b):ℂ)*∫x:ℝ,(gauss (π^2/b) x:ℂ)*((hyperWeight n).w x:ℂ)
  rw [←H,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  push_cast;ring

#print axioms gauss_transform
#print axioms dual_partition
end AdS5CFT4.Localization.BoundaryMatter
