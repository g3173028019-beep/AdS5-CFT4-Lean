import AdS5CFT4.SUSY.ModularSpectralIsotropy
import Mathlib.Data.Matrix.Mul

/-! At an actual duality-invariant conformal field theory,
the *physical integrated marginal operator* is a tangent
covector. Its transformation law under unitary duality on
the local Hilbert space is the physical input; it is not
derived by differentiating a coupling-dependent choice of
eigenstate frame. The following exact phase selection rules
only use the operator transformation at the fixed point. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Complex Matrix
variable {I:Type*}[Fintype I][DecidableEq I]

abbrev Source(I:Type*):=ℂ→ₗ[ℝ] Matrix I I ℂ

def Covariant (V:Source I)(u:I→ℂ)(c:ℝ)(z:ℂ):Prop:=
  ∀v, diagonal u*V v=V (tangent c z v)*diagonal u

theorem actual_entry_covariance(V:Source I)(u:I→ℂ){c:ℝ}{z:ℂ}
    (W:Covariant V u c z)(v:ℂ)(i j:I):
    u i*V v i j=V (tangent c z v) i j*u j:=by
  have H:=congrArg (fun M:Matrix I I ℂ=>M i j) (W v)
  simpa only [diagonal_mul,mul_diagonal] using H

theorem S_transition_rule(V:Source I)(u:I→ℂ)(W:Covariant V u 0 Complex.I)
    (v:ℂ)(i j:I):u i+u j≠0→V v i j=0:=by
  have H:=actual_entry_covariance V u W v i j
  rw [tangent_apply,S_slope,neg_one_mul,map_neg] at H
  change u i*V v i j=(-V v i j)*u j at H
  have E:(u i+u j)*V v i j=0:=by linear_combination H
  intro J
  exact (mul_eq_zero.mp E).resolve_left J

theorem S_same_phase_zero(V:Source I)(u:I→ℂ)(W:Covariant V u 0 Complex.I)
    (v:ℂ)(i j:I)(Q:u i=u j)(N:u j≠0):V v i j=0:=by
  apply S_transition_rule V u W v i j
  rw [Q,←two_mul]
  exact mul_ne_zero (by norm_num) N

lemma source_axis(V:Source I)(a b:ℝ)(i j:I):
    V (axis a b) i j=(a:ℂ)*V 1 i j+(b:ℂ)*V Complex.I i j:=by
  rw [axis,map_add,map_smul,map_smul]
  rfl

def chargedPlus(V:Source I):Matrix I I ℂ:=fun i j=>V 1 i j-Complex.I*V Complex.I i j
def chargedMinus(V:Source I):Matrix I I ℂ:=fun i j=>V 1 i j+Complex.I*V Complex.I i j

lemma actual_phase_plus:slope (-1) rho=(-1/2:ℂ)+(bθ:ℂ)*Complex.I:=by
  rw [STinv_slope]
  apply Complex.ext <;>simp [rho_re,rho_im,bθ,Complex.mul_re,Complex.mul_im] <;>ring

theorem STinv_plus(V:Source I)(u:I→ℂ)(W:Covariant V u (-1) rho)(i j:I):
    (u i-slope (-1) rho*u j)*chargedPlus V i j=0:=by
  have A:=actual_entry_covariance V u W 1 i j
  have B:=actual_entry_covariance V u W Complex.I i j
  rw [R_one,source_axis] at A
  rw [R_I,source_axis] at B
  rw [actual_phase_plus,chargedPlus]
  push_cast at A B
  linear_combination A-Complex.I*B+(↑bθ*V Complex.I i j*u j)*Complex.I_sq

theorem STinv_minus(V:Source I)(u:I→ℂ)(W:Covariant V u (-1) rho)(i j:I):
    (u i-star (slope (-1) rho)*u j)*chargedMinus V i j=0:=by
  have A:=actual_entry_covariance V u W 1 i j
  have B:=actual_entry_covariance V u W Complex.I i j
  rw [R_one,source_axis] at A
  rw [R_I,source_axis] at B
  rw [actual_phase_plus,chargedMinus]
  simp only [map_add,map_mul,map_neg,map_div₀,map_one,map_ofNat,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_I]
  push_cast at A B
  linear_combination A+Complex.I*B+(↑bθ*V Complex.I i j*u j)*Complex.I_sq

theorem STinv_diagonal_zero(V:Source I)(u:I→ℂ)(W:Covariant V u (-1) rho)
    (i:I)(N:u i≠0):V 1 i i=0 ∧ V Complex.I i i=0:=by
  have Q:slope (-1) rho≠1:=by
    rw [actual_phase_plus]
    intro H
    have E:=congrArg Complex.re H
    norm_num [Complex.mul_re] at E
  have Q':star (slope (-1) rho)≠1:=by
    intro H
    apply Q
    simpa using congrArg star H
  have A:=STinv_plus V u W i i
  have B:=STinv_minus V u W i i
  have A':((1-slope (-1) rho)*u i)*chargedPlus V i i=0:=by linear_combination A
  have B':((1-star (slope (-1) rho))*u i)*chargedMinus V i i=0:=by linear_combination B
  have AZ:chargedPlus V i i=0:=(mul_eq_zero.mp A').resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm Q)) N)
  have BZ:chargedMinus V i i=0:=(mul_eq_zero.mp B').resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm Q')) N)
  unfold chargedPlus at AZ
  unfold chargedMinus at BZ
  constructor
  · linear_combination (AZ+BZ)/2
  · linear_combination (AZ-BZ)*Complex.I/2+V Complex.I i i*Complex.I_sq

#print axioms S_transition_rule
#print axioms STinv_plus
#print axioms STinv_minus
#print axioms STinv_diagonal_zero
end AdS5CFT4.SUSY.ModularSpectrum
