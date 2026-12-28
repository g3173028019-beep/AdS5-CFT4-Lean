import AdS5CFT4.Protected.S5HeatTraceMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
noncomputable section
namespace AdS5CFT4.Protected.H5SplitHeat
open MeasureTheory Real
lemma base2:(∫x:ℝ,x^2*Real.exp (-x^2))=Real.sqrt π/2:=by
 change (∫x:ℝ,x^(2*1)*Real.exp (-x^2))=_
 rw [S5Heat.real_even_moment 1]
 norm_num
 rw [show (3/2:ℝ)=1/2+1 by ring,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
lemma base4:(∫x:ℝ,x^4*Real.exp (-x^2))=3*Real.sqrt π/4:=by
 change (∫x:ℝ,x^(2*2)*Real.exp (-x^2))=_
 rw [S5Heat.real_even_moment 2]
 norm_num
 rw [show (5/2:ℝ)=1/2+1+1 by ring,Real.Gamma_add_one (by norm_num),Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
lemma scaled_moment2(h:ℝ)(H:0<h):(∫x:ℝ,x^2*Real.exp (-h^2*x^2))=(Real.sqrt π/2)/h^3:=by
 let f:ℝ→ℝ:=fun x=>x^2*Real.exp (-x^2)
 have E:(fun x:ℝ=>x^2*Real.exp (-h^2*x^2))=fun x=>h⁻¹^2*f (h*x):=by
  funext x;unfold f;rw [show -(h*x)^2= -h^2*x^2 by ring]
  field_simp [H.ne'] <;>ring
 rw [E,integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr H),smul_eq_mul]
 change h⁻¹^2*(h⁻¹*(∫x:ℝ,x^2*Real.exp (-x^2)))=_
 rw [base2];field_simp [H.ne'] <;>ring
lemma scaled_moment4(h:ℝ)(H:0<h):(∫x:ℝ,x^4*Real.exp (-h^2*x^2))=(3*Real.sqrt π/4)/h^5:=by
 let f:ℝ→ℝ:=fun x=>x^4*Real.exp (-x^2)
 have E:(fun x:ℝ=>x^4*Real.exp (-h^2*x^2))=fun x=>h⁻¹^4*f (h*x):=by
  funext x;unfold f;rw [show -(h*x)^2= -h^2*x^2 by ring]
  field_simp [H.ne'] <;>ring
 rw [E,integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr H),smul_eq_mul]
 change h⁻¹^4*(h⁻¹*(∫x:ℝ,x^4*Real.exp (-x^2)))=_
 rw [base4];field_simp [H.ne'] <;>ring
#print axioms scaled_moment2
#print axioms scaled_moment4
end AdS5CFT4.Protected.H5SplitHeat
