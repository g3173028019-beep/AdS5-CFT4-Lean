import AdS5CFT4.Perturbative.QSCPhysicalSeedPowers
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual row-sum operator norm bounds on the physical
diagonal complex powers in the finite-spin Konishi
charge window. All real exponents lie in [-4,4]. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Real
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem powerDiag_growth(z:ℂ)(s:Vec4)(Z:1≤‖z‖)(K:∀a,(s a).im=0)(T:∀a,(s a).re≤4):
    ‖powerDiag z s‖≤‖z‖^4:=by
  have N:z≠0:=by intro J;rw [J,norm_zero] at Z;linarith
  unfold powerDiag
  rw [linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  rw [norm_cpow_of_ne_zero N,K a,mul_zero,Real.exp_zero,div_one,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le Z (T a)

theorem kinM_im(a:Fin 4):(kinM a).im=0:=by fin_cases a <;>norm_num [kinM]

theorem kin_diag_bounds(z:ℂ)(d:ℝ)(D:4<d)(E:d<5)(Z:1≤‖z‖):
    ‖powerDiag z kinM‖≤‖z‖^4 ∧ ‖powerDiag z (fun a=> -kinM a)‖≤‖z‖^4 ∧
      ‖powerDiag z (kinH d)‖≤‖z‖^4 ∧ ‖powerDiag z (fun i=> -kinH d i)‖≤‖z‖^4:=by
  refine ⟨powerDiag_growth z _ Z kinM_im ?_,
    powerDiag_growth z _ Z (fun a=>by simp [kinM_im a]) ?_,
    powerDiag_growth z _ Z (kinH_real d) ?_,
    powerDiag_growth z _ Z (fun a=>by simp [kinH_real d a]) ?_⟩
  all_goals intro a; fin_cases a <;>norm_num [kinH,kinM,Complex.div_re,Complex.add_re,Complex.sub_re] <;>linarith

theorem physical_norm_mul3(A B C:Mat4):‖A*B*C‖≤‖A‖*‖B‖*‖C‖:=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

theorem full_seed_inverse_factor {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ)
    (Z:z≠0)(D:det (S.matrix z⁻¹)≠0):
    (S.full z)⁻¹=powerDiag z (fun a=> -kinH d a)*(S.matrix z⁻¹)⁻¹*powerDiag z kinM:=by
  let A:=powerDiag z (fun a=> -kinM a)
  let B:=S.matrix z⁻¹
  let C:=powerDiag z (kinH d)
  let X:=powerDiag z (fun a=> -kinH d a)
  let Y:=powerDiag z kinM
  have E:A*Y=1:=(powerDiag_inverse z kinM Z).2
  have F:C*X=1:=(powerDiag_inverse z (kinH d) Z).1
  have H:S.full z*(X*B⁻¹*Y)=1:=by
    change A*B*C*(X*B⁻¹*Y)=1
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc (A*B) C X,F,mul_one,
      Matrix.mul_assoc A B B⁻¹,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr D),mul_one,E]
  exact Matrix.inv_eq_right_inv H

theorem full_seed_inverse_bound {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(z:ℂ)
    (D:4<d)(E:d<5)(Z:1≤‖z‖)(N:det (S.matrix z⁻¹)≠0)(C:ℝ)
    (B:‖(S.matrix z⁻¹)⁻¹‖≤C):
    ‖(S.full z)⁻¹‖≤C*‖z‖^8:=by
  have Z0:z≠0:=by intro J;rw [J,norm_zero] at Z;linarith
  have C0:0≤C:=(norm_nonneg _).trans B
  obtain ⟨M,_,_,H⟩:=kin_diag_bounds z d D E Z
  rw [full_seed_inverse_factor S z Z0 N]
  calc
    _≤‖powerDiag z (fun a=> -kinH d a)‖*‖(S.matrix z⁻¹)⁻¹‖*‖powerDiag z kinM‖:=physical_norm_mul3 _ _ _
    _≤‖z‖^4*C*‖z‖^4:=by
      exact mul_le_mul (mul_le_mul H B (norm_nonneg _) (by positivity)) M (norm_nonneg _) (by positivity)
    _=_:=by ring

#print axioms powerDiag_growth
#print axioms full_seed_inverse_factor
#print axioms full_seed_inverse_bound
end AdS5CFT4.Perturbative.QSC.MixedQ
