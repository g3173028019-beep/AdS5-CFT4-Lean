import AdS5CFT4.Protected.S5HeatTraceRemainder
import Mathlib.MeasureTheory.Integral.Gamma
/-! Actual zero-dual lattice Gaussian moments. The positive
half-line Gamma integrals and their even real reflection fix
both local heat coefficients independently of a fitted expansion. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Heat
open MeasureTheory Real Complex Set
open scoped SchwartzMap FourierTransform
lemma real_even_moment(k:ℕ):
 (∫x:ℝ,x^(2*k)*Real.exp (-x^2))=Real.Gamma ((((2*k:ℕ):ℝ)+1)/2):=by
 have H:=_root_.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=((2*k:ℕ):ℝ)) (by norm_num)
   (by linarith [Nat.cast_nonneg (α:=ℝ) (2*k)])
 simp only [Real.rpow_natCast,Real.rpow_two] at H
 have E:(fun x:ℝ=>|x|^(2*k)*Real.exp (-|x|^2))=(fun x:ℝ=>x^(2*k)*Real.exp (-x^2)):=by
   funext x
   simp only [pow_mul,sq_abs]
 rw [←E]
 change (∫x:ℝ,(fun y:ℝ=>y^(2*k)*Real.exp (-y^2)) |x|)=_
 rw [integral_comp_abs (f:=fun y:ℝ=>y^(2*k)*Real.exp (-y^2)),H]
 ring

theorem zero_mode_even(k:ℕ):
 𝓕 (base (2*k)) 0=(Real.Gamma ((((2*k:ℕ):ℝ)+1)/2):ℂ):=by
 rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
 simp only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,base_apply]
 rw [show (∫x:ℝ,((x^(2*k)*Real.exp (-x^2):ℝ):ℂ))=(((∫x:ℝ,x^(2*k)*Real.exp (-x^2)):ℝ):ℂ) from integral_ofReal,real_even_moment]

theorem zero2:𝓕 (base 2) 0=(Real.sqrt Real.pi/2:ℝ):=by
 change 𝓕 (base (2*1)) 0=_
 rw [zero_mode_even]
 norm_num
 rw [show (3/2:ℝ)=1/2+1 by ring,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
 push_cast
 ring

theorem zero4:𝓕 (base 4) 0=(3*Real.sqrt Real.pi/4:ℝ):=by
 change 𝓕 (base (2*2)) 0=_
 rw [zero_mode_even]
 norm_num
 rw [show (5/2:ℝ)=1/2+1+1 by ring,
   Real.Gamma_add_one (by norm_num),Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
 push_cast
 ring

#print axioms zero2
#print axioms zero4
end AdS5CFT4.Protected.S5Heat
