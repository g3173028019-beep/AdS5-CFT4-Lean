import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Actual universal mirror TBA kernel of arXiv:0907.2647 §3 Eq.(3.4).
Here G is the source coupling in shifts ±i/G (in the convention
g=√λ/(4π), G=2g). The sum of two opposite imaginary shifts inside
the principal strip is a positive real Cauchy ridge. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorTBA
open Real Complex
set_option backward.isDefEq.respectTransparency false

def a(G:ℝ):ℝ:=π*G/2

def sKernel(G:ℝ)(z:ℂ):ℂ:=(G:ℂ)/(4*Complex.cosh ((a G:ℂ)*z))

def realShift(G b u:ℝ):ℂ:=(G:ℂ)/(4*Complex.cosh (((a G*u:ℝ):ℂ)+(b:ℂ)*I))

def Dplus(G b u:ℝ):ℂ:=
  ((Real.cosh (a G*u)*Real.cos b:ℝ):ℂ)+
    I*((Real.sinh (a G*u)*Real.sin b:ℝ):ℂ)

def Dminus(G b u:ℝ):ℂ:=
  ((Real.cosh (a G*u)*Real.cos b:ℝ):ℂ)-
    I*((Real.sinh (a G*u)*Real.sin b:ℝ):ℂ)

def ridge(G b u:ℝ):ℝ:=G/2*Real.cosh (a G*u)*Real.cos b/
  (Real.sinh (a G*u)^2+Real.cos b^2)

theorem a_pos{G:ℝ}(H:0<G):0<a G:=by unfold a;positivity

theorem literal_shift {G:ℝ}(H:0<G)(b u:ℝ):
    sKernel G ((u:ℂ)+(b/a G:ℝ)*I)=realShift G b u:=by
  have E:((a G:ℝ):ℂ)*((u:ℂ)+((b/a G:ℝ):ℂ)*I)=
      ((a G*u:ℝ):ℂ)+(b:ℂ)*I:=by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (a_pos H).ne'] <;>ring
  unfold sKernel realShift
  rw [E]

theorem Dplus_actual(G b u:ℝ):
    Complex.cosh (((a G*u:ℝ):ℂ)+(b:ℂ)*I)=Dplus G b u:=by
  rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
    ←Complex.ofReal_cosh,←Complex.ofReal_sinh,←Complex.ofReal_cos,←Complex.ofReal_sin]
  unfold Dplus
  push_cast
  ring

theorem Dminus_actual(G b u:ℝ):
    Complex.cosh (((a G*u:ℝ):ℂ)+(-b:ℝ)*I)=Dminus G b u:=by
  rw [Dplus_actual]
  unfold Dplus Dminus
  rw [Real.cos_neg,Real.sin_neg]
  push_cast
  ring

theorem Dplus_nonzero(G b u:ℝ)(B:0<Real.cos b):Dplus G b u≠0:=by
  intro E
  have R:=congrArg Complex.re E
  unfold Dplus at R
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,add_zero,Complex.zero_re] at R
  exact (mul_pos (Real.cosh_pos _) B).ne' R

theorem Dminus_nonzero(G b u:ℝ)(B:0<Real.cos b):Dminus G b u≠0:=by
  intro E
  have R:=congrArg Complex.re E
  unfold Dminus at R
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,Complex.zero_re] at R
  exact (mul_pos (Real.cosh_pos _) B).ne' R

theorem denominator_product(G b u:ℝ):
    Dplus G b u*Dminus G b u=((Real.sinh (a G*u)^2+Real.cos b^2:ℝ):ℂ):=by
  have C:=Real.cosh_sq_sub_sinh_sq (a G*u)
  have S:=Real.sin_sq_add_cos_sq b
  have C' := congrArg (fun x:ℝ=>(x:ℂ)) C
  have S' := congrArg (fun x:ℝ=>(x:ℂ)) S
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] at C' S'
  unfold Dplus Dminus
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow]
  ring_nf
  rw [Complex.I_sq]
  linear_combination (((Real.cos b:ℝ):ℂ)^2)*C'+(((Real.sinh (a G*u):ℝ):ℂ)^2)*S'

theorem actual_shift_pair(G b u:ℝ)(B:0<Real.cos b):
    realShift G b u+realShift G (-b) u=(ridge G b u:ℂ):=by
  have P:=Dplus_nonzero G b u B
  have Q:=Dminus_nonzero G b u B
  have R:((Real.sinh (a G*u)^2+Real.cos b^2:ℝ):ℂ)≠0:=
    Complex.ofReal_ne_zero.mpr (by positivity)
  unfold realShift
  rw [Dplus_actual,Dminus_actual]
  unfold ridge
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show (G:ℂ)/(4*Dplus G b u)+(G:ℂ)/(4*Dminus G b u)=
    (G:ℂ)*(Dplus G b u+Dminus G b u)/(4*(Dplus G b u*Dminus G b u)) by
      field_simp [P,Q] <;>ring,denominator_product]
  unfold Dplus Dminus
  simp only [Complex.ofReal_mul]
  field_simp [R] <;>ring

theorem ridge_positive {G b u:ℝ}(H:0<G)(B:0<Real.cos b):0<ridge G b u:=by
  unfold ridge
  positivity [Real.cosh_pos (a G*u)]

#print axioms actual_shift_pair
#print axioms literal_shift
end AdS5CFT4.Perturbative.MirrorTBA
