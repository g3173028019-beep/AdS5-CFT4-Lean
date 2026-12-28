import AdS5CFT4.Gauge.TensorHorizonAnalyticModes
/-! First two explicit local tensor Matsubara obstructions from the
actual coefficient matrix. They are complex momenta in the lower
frequency half-plane, not proofs of a global boundary pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries Real
open scoped PowerSeries
theorem residual_constant (q κ:ℂ):
    residual q κ (1:ℂ⟦X⟧)=seriesR q κ:=by
  simp [residual,lowerOp]
theorem residual_linear (q κ:ℂ):
    residual q κ X=C (4+2*q)+lowQ q+seriesR q κ*X:=by
  simp [residual,lowerOp,add_assoc]
theorem level_one_det (κ:ℂ):(hMatrix 1 κ).det=-6-κ:=by
  rw [Matrix.det_fin_one]
  change coeff 0 (residual (horizonQ 1) κ (monomial 0 1))=_
  rw [monomial_zero_eq_C_apply,map_one,residual_constant]
  norm_num [seriesR,horizonQ,coeff_C_mul,coeff_C,coeff_X]
theorem level_two_det (κ:ℂ):(hMatrix 2 κ).det=κ^2+24*κ+96:=by
  have A:hMatrix 2 κ 0 0= -12-κ:=by
    change coeff 0 (residual (horizonQ 2) κ (monomial 0 1))=_
    rw [monomial_zero_eq_C_apply,map_one,residual_constant]
    norm_num [seriesR,horizonQ,coeff_C_mul,coeff_C,coeff_X]
  have C1:hMatrix 2 κ 1 0=κ:=by
    change coeff 1 (residual (horizonQ 2) κ (monomial 0 1))=_
    rw [monomial_zero_eq_C_apply,map_one,residual_constant]
    norm_num [seriesR,horizonQ,coeff_C_mul,coeff_C,coeff_X]
  have B:hMatrix 2 κ 0 1= -4:=by
    change coeff 0 (residual (horizonQ 2) κ (monomial 1 1))=_
    rw [←X_eq,residual_linear]
    norm_num [lowQ,seriesR,horizonQ,add_mul,sub_mul,mul_assoc,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
  have D:hMatrix 2 κ 1 1= -8-κ:=by
    change coeff 1 (residual (horizonQ 2) κ (monomial 1 1))=_
    rw [←X_eq,residual_linear]
    norm_num [lowQ,seriesR,horizonQ,add_mul,sub_mul,mul_assoc,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,pow_succ]
    ring
  rw [Matrix.det_fin_two,A,B,C1,D];ring
theorem level_one_root (κ:ℂ):(hMatrix 1 κ).det=0↔κ= -6:=by
  rw [level_one_det];constructor<;>intro h<;>linear_combination -h
theorem level_two_roots (κ:ℂ):(hMatrix 2 κ).det=0↔
    κ= -12+4*(Real.sqrt 3:ℂ) ∨ κ= -12-4*(Real.sqrt 3:ℂ):=by
  have S:(Real.sqrt 3:ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have E:κ^2+24*κ+96=(κ-(-12+4*(Real.sqrt 3:ℂ)))*(κ-(-12-4*(Real.sqrt 3:ℂ))):=by
    linear_combination 16*S
  rw [level_two_det,E,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem level_two_distinct :
    (-12+4*(Real.sqrt 3:ℂ))≠(-12-4*(Real.sqrt 3:ℂ)):=by
  intro E
  have Z:(Real.sqrt 3:ℂ)=0:=by linear_combination E/8
  have R:Real.sqrt 3≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
  exact R (ofReal_eq_zero.mp Z)
#print axioms level_one_root
#print axioms level_two_roots
#print axioms level_two_distinct
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

