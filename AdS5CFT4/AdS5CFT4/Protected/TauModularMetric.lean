import AdS5CFT4.Moduli.ChargeCovariance
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! The actual coordinate Jacobian of the upper-half-plane Möbius
action and covariance of the independently derived marginal metric.
This is a kinematic check of the normalization. It does not assert
nonperturbative Montonen–Olive duality of the interacting spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open Matrix UpperHalfPlane Complex
open scoped MatrixGroups UpperHalfPlane
def mobius(M:SL(2,ℤ))(z:ℂ):ℂ:=
 ((M 0 0:ℂ)*z+(M 0 1:ℂ))/((M 1 0:ℂ)*z+(M 1 1:ℂ))
lemma original_mobius(M:SL(2,ℤ))(τ:ℍ):mobius M (τ:ℂ)=((M • τ:ℍ):ℂ):=by
 rw [UpperHalfPlane.coe_specialLinearGroup_apply]
 simp [mobius]
theorem actual_mobius_derivative(M:SL(2,ℤ))(τ:ℍ):
 HasDerivAt (mobius M) (1/(denom M τ)^2) (τ:ℂ):=by
 have detZ : M 0 0*M 1 1-M 0 1*M 1 0 = 1:=by simpa only [Matrix.det_fin_two] using M.det_coe
 have hdet:(M 0 0:ℂ)*(M 1 1:ℂ)-(M 0 1:ℂ)*(M 1 0:ℂ)=1:=by exact_mod_cast detZ
 have hd: (M 1 0:ℂ)*(τ:ℂ)+(M 1 1:ℂ)≠0:=by
   simpa only [ModularGroup.denom_apply,Complex.ofReal_intCast] using denom_ne_zero (M : GL (Fin 2) ℝ) τ
 have A:=(((hasDerivAt_id' (τ:ℂ)).const_mul (M 0 0:ℂ)).add_const (M 0 1:ℂ))
 have B:=(((hasDerivAt_id' (τ:ℂ)).const_mul (M 1 0:ℂ)).add_const (M 1 1:ℂ))
 unfold mobius
 convert A.fun_div B hd using 1
 rw [ModularGroup.denom_apply]
 simp only [Complex.ofReal_intCast,mul_one]
 field_simp [hd]
 linear_combination -hdet
def tangentMetric(C:ℝ)(τ:ℍ)(v:ℂ):ℝ:=C*normSq v/τ.im^2
theorem measured_metric_covariance(C:ℝ)(M:SL(2,ℤ))(τ:ℍ)(v:ℂ):
 tangentMetric C (M • τ) ((deriv (mobius M) (τ:ℂ))*v)=tangentMetric C τ v:=by
 rw [(actual_mobius_derivative M τ).deriv]
 unfold tangentMetric
 rw [normSq_mul,normSq_div,map_pow normSq,ModularGroup.im_smul_eq_div_normSq]
 norm_num
 have H:normSq (denom M τ)≠0:=(normSq_pos.mpr (denom_ne_zero _ _)).ne'
 field_simp [H,τ.im_pos.ne'] <;>ring
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.actual_mobius_derivative
#print axioms AdS5CFT4.Protected.Tau.measured_metric_covariance
