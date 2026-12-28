import AdS5CFT4.Localization.CuspLaurentBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
/-! Giombi--Komatsu arXiv:1802.05201v3 §5, actual compact
parametrization z=exp(2πiu) of the near-BPS charged cusp contour.
The selected planar localization and integrability QSC identification
remain physical inputs. The involution z↦−1/z is a literal real
circle reflection; the original bilinear (not Hermitian) measure
transforms with z². This gives the mixed Laurent Gram identities
for every polynomial of the invariant X=g(z−z⁻¹). -/
noncomputable section
open Complex MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CuspLaurent
open SchurGas

def minusWave(u:ℝ):ℂ:=char 1 u-char (-1) u
def variableX(g:ℝ)(u:ℝ):ℂ:=(g:ℂ)*minusWave u
def reflect(u:ℝ):ℝ:=1/2-u
def density(g a:ℝ)(u:ℝ):ℂ:=
    char (-1) u*Complex.sinh (2*Real.pi*(g:ℂ)*wave u)*
      Complex.exp ((a:ℂ)*variableX g u)/(2*Real.pi*(g:ℂ))
def moment(g a:ℝ)(n:ℤ):ℂ:=∫u,char n u*density g a u ∂circle

lemma char_shift(d:ℤ)(u:ℝ):char d (u+1)=char d u:=by
  have E:char d (u+1)=char d u*char d 1:=by unfold char;rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [E]
  unfold char
  simp only [Complex.ofReal_one]
  rw [mul_one,Complex.exp_int_mul_two_pi_mul_I,mul_one]
lemma char_reflect_one(u:ℝ):char 1 (reflect u)=-char (-1) u:=by
  unfold char reflect
  push_cast
  rw [show (1:ℂ)*(2*Real.pi*I)*(1/2-(u:ℂ))=Real.pi*I+(-1)*(2*Real.pi*I)*(u:ℂ) by ring,
    Complex.exp_add,Complex.exp_pi_mul_I]
  ring
lemma char_reflect_neg(u:ℝ):char (-1) (reflect u)=-char 1 u:=by
  have H:=char_reflect_one (reflect u)
  have E:reflect (reflect u)=u:=by unfold reflect;ring
  rw [E] at H
  simpa only [neg_neg] using (congrArg Neg.neg H).symm
lemma char_prod_inverse(u:ℝ):char 1 u*char (-1) u=1:=by rw [←char_add];norm_num [char_zero]
lemma char_two(u:ℝ):char 2 u=char 1 u*char 1 u:=by rw [←char_add];norm_num
lemma wave_reflect(u:ℝ):wave (reflect u)= -wave u:=by unfold wave; rw [char_reflect_one,char_reflect_neg];ring
lemma X_reflect(g u:ℝ):variableX g (reflect u)=variableX g u:=by
  unfold variableX minusWave
  rw [char_reflect_one,char_reflect_neg]
  ring
lemma char_shift_periodic(d:ℤ):Function.Periodic (char d) 1:=char_shift d
lemma density_periodic(g a:ℝ):Function.Periodic (density g a) 1:=by
  intro u
  unfold density variableX minusWave wave
  simp_rw [char_shift]
lemma X_periodic(g:ℝ):Function.Periodic (variableX g) 1:=by
  intro u
  unfold variableX minusWave
  simp_rw [char_shift]
lemma density_reflect(g a u:ℝ):density g a (reflect u)=char 2 u*density g a u:=by
  unfold density
  rw [char_reflect_neg,wave_reflect,X_reflect]
  rw [show 2*(Real.pi:ℂ)*(g:ℂ)*(-wave u)=-(2*(Real.pi:ℂ)*(g:ℂ)*wave u) by ring,Complex.sinh_neg]
  rw [char_two]
  have C:=char_prod_inverse u
  rw [show char 1 u*char 1 u*(char (-1) u*Complex.sinh (2*Real.pi*(g:ℂ)*wave u)*
      Complex.exp ((a:ℂ)*variableX g u)/(2*Real.pi*(g:ℂ)))=
      (char 1 u*char (-1) u)*(char 1 u*Complex.sinh (2*Real.pi*(g:ℂ)*wave u)*
      Complex.exp ((a:ℂ)*variableX g u)/(2*Real.pi*(g:ℂ))) by ring,C,one_mul]
  ring
theorem reflected_integral(f:ℝ→ℂ)(F:Function.Periodic f 1):
    (∫u,f (reflect u) ∂circle)=∫u,f u ∂circle:=by
  unfold circle reflect
  rw [←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left]
  have H:=F.intervalIntegral_add_eq (-1/2) 0
  convert H using 2 <;>norm_num
def read(g a:ℝ)(n:ℤ)(p:Polynomial ℂ):ℂ:=
    ∫u,char n u*density g a u*p.eval (variableX g u) ∂circle
lemma read_periodic(g a:ℝ)(n:ℤ)(p:Polynomial ℂ):
    Function.Periodic (fun u↦char n u*density g a u*p.eval (variableX g u)) 1:=by
  intro u
  change char n (u+1)*density g a (u+1)*p.eval (variableX g (u+1))=char n u*density g a u*p.eval (variableX g u)
  rw [char_shift,density_periodic g a u,X_periodic g u]
theorem odd_orthogonality(g a:ℝ)(p:Polynomial ℂ):read g a 1 p=0:=by
  have H:=reflected_integral _ (read_periodic g a 1 p)
  simp_rw [char_reflect_one,density_reflect,X_reflect] at H
  have E(u:ℝ):(-char (-1) u)*(char 2 u*density g a u)*p.eval (variableX g u)=
      -(char 1 u*density g a u*p.eval (variableX g u)):=by
    rw [char_two,show (-char (-1) u)*(char 1 u*char 1 u*density g a u)*p.eval (variableX g u)=
      -(char 1 u*char (-1) u)*(char 1 u*density g a u*p.eval (variableX g u)) by ring,
      char_prod_inverse]
    ring
  simp_rw [E,integral_neg] at H
  unfold read
  linear_combination (-1/2:ℂ)*H
theorem shifted_norm(g a:ℝ)(p:Polynomial ℂ):read g a 2 p=read g a 0 p:=by
  have H:=reflected_integral _ (read_periodic g a 0 p)
  simp_rw [char_zero,one_mul,density_reflect,X_reflect] at H
  simpa [read,char_zero] using H
#print axioms reflected_integral
#print axioms odd_orthogonality
#print axioms shifted_norm
end AdS5CFT4.Localization.CuspLaurent
