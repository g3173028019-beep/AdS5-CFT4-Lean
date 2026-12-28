import AdS5CFT4.Perturbative.SL2RLLMeasuredOperator
/-! Bind the selected primary-lowering Lax component directly
to checkR on the two adjacent actual occupation spaces, not
an independently postulated scalar on a primary. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset Matrix

theorem lastMode_primary(n:ℕ):spectrumMode n (Fin.last n)=primaryVec n:=by
  change physicalDesc n n (le_refl n)=primaryVec n
  exact physicalDesc_eq n 0 (le_refl n)

theorem checkR_primary(n:ℕ)(z:ℝ):
    checkR n z (primaryVec n)=rFactor n z • primaryVec n:=by
  have H:=checkR_mode n z (Fin.last n)
  rw [lastMode_primary] at H
  exact H

theorem shape_smul(n:ℕ)(a:ℝ)(w:OccupationSpace n)(x y:ℝ):
    shape n (a • w) x y=a*shape n w x y:=by
  unfold shape
  simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl;intro i _;ring

def lowerPrimaryVector(s:ℕ)(u v:ℝ):OccupationSpace s:=
  ((s+1:ℝ)*((s+1:ℝ)+u-v)) • primaryVec s

theorem lowerPrimaryVector_actual(s:ℕ)(u v x y:ℝ):
    shape s (lowerPrimaryVector s u v) x y=
      laxProduct u v 0 1 (primary (s+1)) x y:=by
  rw [lowerPrimaryVector,shape_smul,primary_shape,primary_lower_lax]
  simp

theorem selected_operator_rll(s:ℕ)(u v:ℝ)(U:|u-v|<1):
    checkR s (u-v) (lowerPrimaryVector s u v)=
      rFactor (s+1) (u-v) • lowerPrimaryVector s v u:=by
  apply shape_injective
  funext x y
  unfold lowerPrimaryVector
  rw [map_smul,checkR_primary,shape_smul,shape_smul,shape_smul,shape_smul,primary_shape]
  have H:=r_factor_rll u v U s x y
  unfold primaryResidual at H
  rw [primary_lower_lax,primary_lower_lax] at H
  push_cast at H
  linear_combination H

#print axioms selected_operator_rll
end AdS5CFT4.Perturbative.SL2
