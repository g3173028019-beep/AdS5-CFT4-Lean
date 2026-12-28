import AdS5CFT4.Gauge.TTTWardCurvatureCounterterm
/-! Actual selected counterterm quadratic and cubic blocks. The
linear base curvature is zero for a pure diffeomorphism. The
metric-raising term cancels between the two fibre polarizations,
while the mixed Ricci part yields the required nonzero p⁴ contact. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic Matrix
open scoped BigOperators

theorem actual_intrinsic_EH_quadratic(f f0 f1:ℝ):
    tangentFactor (block 0 0 f) (grad 0 0 0 0 f0 f1) 0= -(f0^2+f1^2)/2:=by
  simp only [tangentFactor,vol_zero,one_mul,tangentCell,inv_zero,gamma_zero,gammaPair]
  norm_num [Matrix.one_apply,lowerGamma,grad,block,Fin.sum_univ_four]
  ring

theorem actual_CT_if_fibre_Ricci(H:M)(D:I→M)(E:DD)(c:ℝ)(hR:∀i j,ricci1 E i j=block 0 0 c i j):
    ctN H D E 0=2*c^2:=by
  unfold ctN pairN traceN
  simp_rw [raisedN_zero,hR]
  rw [vol_zero]
  norm_num [block,Fin.sum_univ_four]
  ring

theorem actual_CT_cubic_if_fibre_Ricci(a b f:ℝ)(D:I→M)(E:DD)(c:ℝ)
    (hR:∀i j,ricci1 E i j=block 0 0 c i j):
    ctCubic (block a b f) D E=2*c*(ricci2 (block a b f) D E 2 2-ricci2 (block a b f) D E 3 3):=by
  unfold ctCubic pair1 trace0
  simp_rw [hR]
  unfold raised1
  simp_rw [hR]
  norm_num [block,Fin.sum_univ_four]
  ring

theorem actual_CT_block_cubic(a b f a0 a1 b0 b1 f0 f1 a00 a01 a11 b00 b01 b11 f00 f01 f11:ℝ)
    (hp:a00/2-a11/2+b01=0):
    ctCubic (block a b f) (grad a0 a1 b0 b1 f0 f1) (hess a00 a01 a11 b00 b01 b11 f00 f01 f11)=
      -(f00+f11)*2*ricciMix a b a0 a1 b0 b1 f0 f1 f00 f01 f11:=by
  have H(i j:I):ricci1 (hess a00 a01 a11 b00 b01 b11 f00 f01 f11) i j=
      block 0 0 (-(f00+f11)/2) i j:=by
    rw [actual_ricci_first_block,first_pure_base_zero _ _ _ _ _ hp]
  rw [actual_CT_cubic_if_fibre_Ricci _ _ _ _ _ _ H,actual_ricci_second_fibre22,actual_ricci_second_fibre33]
  ring

theorem actual_CT_block_quadratic(a b f a0 a1 b0 b1 f0 f1 a00 a01 a11 b00 b01 b11 f00 f01 f11:ℝ)
    (hp:a00/2-a11/2+b01=0):
    ctN (block a b f) (grad a0 a1 b0 b1 f0 f1) (hess a00 a01 a11 b00 b01 b11 f00 f01 f11) 0=
      (f00+f11)^2/2:=by
  have H(i j:I):ricci1 (hess a00 a01 a11 b00 b01 b11 f00 f01 f11) i j=
      block 0 0 (-(f00+f11)/2) i j:=by
    rw [actual_ricci_first_block,first_pure_base_zero _ _ _ _ _ hp]
  rw [actual_CT_if_fibre_Ricci _ _ _ _ H]
  ring
#print axioms actual_intrinsic_EH_quadratic
#print axioms actual_CT_block_cubic
#print axioms actual_CT_block_quadratic
end AdS5CFT4.Gauge.TTTWard
