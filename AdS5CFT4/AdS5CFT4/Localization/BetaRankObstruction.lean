import AdS5CFT4.Localization.BetaMonomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # Necessary rank/period obstruction for any invertible q-commuting pair
The obstruction follows from the literal finite-dimensional determinants,
not from a representation-theory ansatz. For q=exp(−2πiβ), irrational
β admits no such pair of positive rank. For rational q=χ(m) of exact
denominator n (m a unit mod n), every invertible pair has dimension
divisible by n. Noninvertible/non-diagonal SU(N) solutions are NOT
excluded by this result.
-/
open Matrix ZMod AddChar Complex
noncomputable section
namespace AdS5CFT4.Localization.BetaRankObstruction

theorem determinant_period {d:ℕ}{X Y:Matrix (Fin d) (Fin d) ℂ}{q:ℂ}
    (X0:X.det≠0)(Y0:Y.det≠0)(E:X*Y=q •(Y*X)):q^d=1:=by
  have H:=congrArg Matrix.det E
  rw [det_mul,det_smul,det_mul,Fintype.card_fin] at H
  apply mul_right_cancel₀ (mul_ne_zero X0 Y0)
  rw [one_mul,mul_comm X.det Y.det]
  simpa [mul_comm X.det Y.det] using H.symm

def phase(β:ℝ):ℂ:=exp (-2*(Real.pi:ℂ)*I*(β:ℂ))

theorem real_period {d:ℕ}{β:ℝ}{X Y:Matrix (Fin d) (Fin d) ℂ}
    (X0:X.det≠0)(Y0:Y.det≠0)(E:X*Y=phase β •(Y*X)):
    ∃k:ℤ,(d:ℝ)*β=k:=by
  have H:=determinant_period X0 Y0 E
  unfold phase at H
  rw [←exp_nat_mul,exp_eq_one_iff] at H
  obtain ⟨k,K⟩:=H
  refine ⟨-k,?_⟩
  have J:=congrArg Complex.im K
  push_cast at *
  simp [Complex.mul_im] at J
  apply mul_right_cancel₀ Real.pi_ne_zero
  push_cast
  linear_combination -J/2

theorem rational_rank {d n:ℕ}[NeZero n]{m:ZMod n}(m0:IsUnit m)
    {X Y:Matrix (Fin d) (Fin d) ℂ}(X0:X.det≠0)(Y0:Y.det≠0)
    (E:X*Y=BetaMonomial.χ m •(Y*X)):n∣d:=by
  have H:=determinant_period X0 Y0 E
  unfold BetaMonomial.χ at H
  rw [←AddChar.map_nsmul_eq_pow,←(stdAddChar (N:=n)).map_zero_eq_one] at H
  have T:=injective_stdAddChar H
  rw [nsmul_eq_mul] at T
  have D:(d:ZMod n)=0:=by
    obtain ⟨u,hu⟩:=m0
    rw [←hu] at T
    have L:=congrArg (fun z:ZMod n ↦z*↑u⁻¹) T
    simpa [mul_assoc] using L
  exact (ZMod.natCast_eq_zero_iff d n).mp D

theorem irrational_obstruction {d:ℕ}(D:0<d){β:ℝ}
    (B:∀k:ℤ,(d:ℝ)*β≠k){X Y:Matrix (Fin d) (Fin d) ℂ}
    (X0:X.det≠0)(Y0:Y.det≠0):X*Y≠phase β •(Y*X):=by
  intro E
  obtain ⟨k,K⟩:=real_period X0 Y0 E
  exact B k K

#print axioms determinant_period
#print axioms rational_rank
#print axioms real_period
end AdS5CFT4.Localization.BetaRankObstruction
