import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
noncomputable section
namespace AdS5CFT4.Protected.H5SplitHeat
open MeasureTheory Real Set
lemma moment_L1(t:ℝ)(ht:0<t)(k:ℕ):Integrable (fun x:ℝ=>x^(2*k)*Real.exp (-t*x^2)):=by
 simpa only [Real.rpow_natCast] using (integrable_rpow_mul_exp_neg_mul_sq (b:=t) ht (s:=((2*k:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*k)]))
theorem measured_even_moment(t:ℝ)(ht:0<t)(k:ℕ):
 (∫x:ℝ,x^(2*k)*Real.exp (-t*x^2))=t^(-((((2*k:ℕ):ℝ)+1)/2))*Real.Gamma ((((2*k:ℕ):ℝ)+1)/2):=by
 have H:=_root_.integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*k:ℕ):ℝ)) (b:=t) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*k)]) ht
 simp only [Real.rpow_natCast,Real.rpow_two] at H
 have E:(fun x:ℝ=>|x|^(2*k)*Real.exp (-t*|x|^2))=(fun x:ℝ=>x^(2*k)*Real.exp (-t*x^2)):=by funext x;simp only [pow_mul,sq_abs]
 rw [←E]
 change (∫x:ℝ,(fun y:ℝ=>y^(2*k)*Real.exp (-t*y^2)) |x|)=_
 rw [integral_comp_abs (f:=fun y:ℝ=>y^(2*k)*Real.exp (-t*y^2)),H]
 ring
lemma moment2(t:ℝ)(ht:0<t):(∫x:ℝ,x^2*Real.exp (-t*x^2))=t^(-(3:ℝ)/2)*Real.sqrt π/2:=by
 change (∫x:ℝ,x^(2*1)*Real.exp (-t*x^2))=_
 rw [measured_even_moment t ht 1]
 norm_num
 rw [show (3/2:ℝ)=1/2+1 by ring,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
lemma moment4(t:ℝ)(ht:0<t):(∫x:ℝ,x^4*Real.exp (-t*x^2))=3*t^(-(5:ℝ)/2)*Real.sqrt π/4:=by
 change (∫x:ℝ,x^(2*2)*Real.exp (-t*x^2))=_
 rw [measured_even_moment t ht 2]
 norm_num
 rw [show (5/2:ℝ)=1/2+1+1 by ring,Real.Gamma_add_one (by norm_num),Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
def spectralDensity(ν:ℝ):ℝ:=ν^2*(1+ν^2)/(24*π^3)
def heatIntegrand(t ν:ℝ):ℝ:=Real.exp (-t*(ν^2+4))*spectralDensity ν
lemma heat_integrand_read(t ν:ℝ):heatIntegrand t ν=Real.exp (-4*t)/(24*π^3)*(ν^2*Real.exp (-t*ν^2)+ν^4*Real.exp (-t*ν^2)):=by
 rw [heatIntegrand,spectralDensity,show -t*(ν^2+4)= -4*t+ -t*ν^2 by ring,Real.exp_add];ring
lemma heat_L1(t:ℝ)(ht:0<t):Integrable (heatIntegrand t):=by
 simp_rw [heat_integrand_read]
 exact ((moment_L1 t ht 1).add (moment_L1 t ht 2)).const_mul _
def heatScale(t:ℝ):ℝ:=Real.exp (-4*t)*(1+2*t/3)
theorem actual_coincident_heat(t:ℝ)(ht:0<t):
 (∫ν:ℝ,heatIntegrand t ν)=Real.sqrt π/(32*π^3)*t^(-(5:ℝ)/2)*heatScale t:=by
 simp_rw [heat_integrand_read]
 rw [integral_const_mul,integral_add (moment_L1 t ht 1) (moment_L1 t ht 2),moment2 t ht,moment4 t ht]
 have H:t^(-(3:ℝ)/2)=t^(-(5:ℝ)/2)*t:=by
   calc _=t^(-(5:ℝ)/2+1):=by congr 1;norm_num
        _=_:=by rw [Real.rpow_add ht,Real.rpow_one]
 rw [H,heatScale];field_simp [Real.pi_ne_zero];ring
theorem measured_split_coincident_heat(Ω:ℝ→ℂ)(hΩ:∀ν,Ω ν=(spectralDensity ν:ℂ))(t:ℝ)(ht:0<t):
 (∫ν:ℝ,(Real.exp (-t*(ν^2+4)):ℂ)*Ω ν)=(Real.sqrt π/(32*π^3)*t^(-(5:ℝ)/2)*heatScale t:ℝ):=by
 simp_rw [hΩ,←Complex.ofReal_mul,←heatIntegrand]
 rw [integral_ofReal,actual_coincident_heat t ht]
lemma actual_relative_heat_slope:HasDerivAt heatScale (-10/3:ℝ) 0:=by
 have A:HasDerivAt (fun t:ℝ=>Real.exp (-4*t)) (-4) 0:=by simpa using (((hasDerivAt_id (0:ℝ)).const_mul (-4:ℝ)).exp)
 have B:HasDerivAt (fun t:ℝ=>1+2*t/3) (2/3) 0:=by simpa using ((((hasDerivAt_id (0:ℝ)).const_mul (2:ℝ)).div_const 3).const_add 1)
 convert A.mul B using 1 <;>norm_num [heatScale]
#print axioms measured_even_moment
#print axioms measured_split_coincident_heat
#print axioms actual_relative_heat_slope
end AdS5CFT4.Protected.H5SplitHeat
