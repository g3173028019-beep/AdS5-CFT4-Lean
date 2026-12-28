import AdS5CFT4.Perturbative.QSCSpinFourBaxter
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Actual distinct real Bethe roots in the selected QSC polynomial
The four roots are explicit square roots of the two positive quadratic
roots. Their reality controls the denominators in the upper-plane
finite-difference inverse, not simply an assumed regularity condition.
The roots satisfy the precise rational Bethe equation from Baxter. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC
open Real Complex

def disc:ℝ:=Real.sqrt (164/245)
def rHi:ℝ:=(13/14+disc)/2
def rLo:ℝ:=(13/14-disc)/2
def aHi:ℝ:=Real.sqrt rHi
def aLo:ℝ:=Real.sqrt rLo

theorem disc_sq:disc^2=164/245:=Real.sq_sqrt (by norm_num)
theorem disc_pos:0<disc:=Real.sqrt_pos.mpr (by norm_num)
theorem disc_small:disc<13/14:=by
  by_contra! K
  nlinarith [disc_sq,mul_nonneg (sub_nonneg.mpr K) (show 0≤disc+13/14 by linarith [disc_pos])]
theorem rHi_pos:0<rHi:=by unfold rHi;linarith [disc_pos]
theorem rLo_pos:0<rLo:=by unfold rLo;linarith [disc_small]
theorem rHiLo:rLo<rHi:=by unfold rLo rHi;linarith [disc_pos]
theorem hiLo_pos:0<aLo∧aLo<aHi:=⟨Real.sqrt_pos.mpr rLo_pos,Real.sqrt_lt_sqrt rLo_pos.le rHiLo⟩
theorem aHi_sq:aHi^2=rHi:=Real.sq_sqrt rHi_pos.le
theorem aLo_sq:aLo^2=rLo:=Real.sq_sqrt rLo_pos.le
theorem r_sum:rHi+rLo=13/14:=by unfold rHi rLo;ring
theorem r_prod:rHi*rLo=27/560:=by unfold rHi rLo;nlinarith [disc_sq]

theorem Q4_factor(z:ℂ):Q4 z=(z-(aHi:ℂ))*(z+aHi)*(z-aLo)*(z+aLo):=by
  have H:(aHi:ℂ)^2=(rHi:ℂ):=by exact_mod_cast aHi_sq
  have L:(aLo:ℂ)^2=(rLo:ℂ):=by exact_mod_cast aLo_sq
  have S:(rHi:ℂ)+(rLo:ℂ)=13/14:=by
    have H:=congrArg Complex.ofReal r_sum
    push_cast at H
    exact H
  have P:(rHi:ℂ)*(rLo:ℂ)=27/560:=by
    have H:=congrArg Complex.ofReal r_prod
    push_cast at H
    exact H
  calc
    Q4 z=(z^2-rHi)*(z^2-rLo):=by
      unfold Q4 evenQuartic
      linear_combination z^2*S-P
    _=_:=by rw [←H,←L];ring

theorem roots4:
    Q4 aHi=0∧Q4 (-aHi)=0∧Q4 aLo=0∧Q4 (-aLo)=0:=by
  simp only [Q4_factor,ofReal_neg,sub_self,neg_add_cancel,mul_zero,zero_mul,zero_add,and_self]

theorem Q4_nonzero_of_im {z:ℂ}(Z:z.im≠0):Q4 z≠0:=by
  rw [Q4_factor]
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero
      · intro H;apply Z;simpa using congrArg Complex.im H
      · intro H;apply Z;simpa using congrArg Complex.im H
    · intro H;apply Z;simpa using congrArg Complex.im H
  · intro H;apply Z;simpa using congrArg Complex.im H

theorem root_Bethe {z:ℂ}(Z:z.im=0)(Q:Q4 z=0):
    ((z+I/2)/(z-I/2))^2= -Q4 (z-I)/Q4 (z+I):=by
  have A:0<(z+I/2).im:=by norm_num [Complex.add_im,Complex.sub_im,Complex.div_im,Z]
  have B:(z-I/2).im<0:=by norm_num [Complex.add_im,Complex.sub_im,Complex.div_im,Z]
  have C:0<(z+I).im:=by simp [Z]
  have D:z-I/2≠0:=by intro H;rw [H,zero_im] at B;exact (lt_irrefl _) B
  have E:=Q4_nonzero_of_im C.ne'
  have H:=Q4_Baxter z
  rw [Q,mul_zero] at H
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero 2 D) E).2
  linear_combination H

theorem norm_root_dist (z:ℂ)(a:ℝ)(Z:0≤z.im):
    z.im≤‖z-(a:ℂ)‖∧z.im≤‖z+(a:ℂ)‖:=by
  constructor
  · simpa [abs_of_nonneg Z] using Complex.abs_im_le_norm (z-(a:ℂ))
  · simpa [abs_of_nonneg Z] using Complex.abs_im_le_norm (z+(a:ℂ))

theorem Q4_norm_lower {z:ℂ}(Z:0≤z.im):z.im^4≤‖Q4 z‖:=by
  rw [Q4_factor,norm_mul,norm_mul,norm_mul]
  have A:=norm_root_dist z aHi Z
  have B:=norm_root_dist z aLo Z
  simpa only [pow_succ,pow_zero,one_mul] using
    mul_le_mul (mul_le_mul (mul_le_mul A.1 A.2 Z (norm_nonneg _)) B.1 Z (by positivity))
      B.2 Z (by positivity)

end AdS5CFT4.Perturbative.QSC
#print axioms AdS5CFT4.Perturbative.QSC.Q4_factor
#print axioms AdS5CFT4.Perturbative.QSC.root_Bethe
#print axioms AdS5CFT4.Perturbative.QSC.Q4_norm_lower
