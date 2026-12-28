import AdS5CFT4.Gauge.TTTWardRicciJet
/-! Intrinsic curvature jets of the actual two-plane block geometry.
The pure base diffeomorphism has a₀₀−a₁₁+2b₀₁=0; the selected
tensor curvature remains diagonal and traceless at first order.
The full second-order fibre Ricci (including metric derivative
terms) fixes the intrinsic curvature-square cubic. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic Matrix
open scoped BigOperators

def hess(a00 a01 a11 b00 b01 b11 f00 f01 f11:ℝ):DD:=
    ![grad a00 a01 b00 b01 f00 f01,grad a01 a11 b01 b11 f01 f11,0,0]
def ricciFirstBlock(a00 a11 b01 f00 f11:ℝ):M:=
    Matrix.diagonal ![a00/2-a11/2+b01,a00/2-a11/2+b01,-(f00+f11)/2,(f00+f11)/2]
def ricciMix(a b a0 a1 b0 b1 f0 f1 f00 f01 f11:ℝ):ℝ:=
    (a*(f00-f11)+(a0+b1)*f0+(b0-a1)*f1)/2+b*f01

set_option maxHeartbeats 850000 in
theorem actual_ricci_first_block(a00 a01 a11 b00 b01 b11 f00 f01 f11:ℝ)(i j:I):
    ricci1 (hess a00 a01 a11 b00 b01 b11 f00 f01 f11) i j=
      ricciFirstBlock a00 a11 b01 f00 f11 i j:=by
  fin_cases i <;> fin_cases j <;>
    norm_num [ricci1,gammaPart0,lowerGamma,hess,grad,block,ricciFirstBlock,
      Matrix.diagonal_apply,Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 850000 in
theorem actual_ricci_second_fibre22(a b f a0 a1 b0 b1 f0 f1 a00 a01 a11 b00 b01 b11 f00 f01 f11:ℝ):
    ricci2 (block a b f) (grad a0 a1 b0 b1 f0 f1) (hess a00 a01 a11 b00 b01 b11 f00 f01 f11) 2 2=
      ricciMix a b a0 a1 b0 b1 f0 f1 f00 f01 f11+(f0^2+f1^2)/2:=by
  norm_num [ricci2,gammaPart1,lowerGamma,hess,grad,block,ricciMix,Fin.sum_univ_four]
  ring
set_option maxHeartbeats 850000 in
theorem actual_ricci_second_fibre33(a b f a0 a1 b0 b1 f0 f1 a00 a01 a11 b00 b01 b11 f00 f01 f11:ℝ):
    ricci2 (block a b f) (grad a0 a1 b0 b1 f0 f1) (hess a00 a01 a11 b00 b01 b11 f00 f01 f11) 3 3=
      -ricciMix a b a0 a1 b0 b1 f0 f1 f00 f01 f11+(f0^2+f1^2)/2:=by
  norm_num [ricci2,gammaPart1,lowerGamma,hess,grad,block,ricciMix,Fin.sum_univ_four]
  ring

theorem first_pure_base_zero(a00 a11 b01 f00 f11:ℝ)(hp:a00/2-a11/2+b01=0):
    ricciFirstBlock a00 a11 b01 f00 f11=block 0 0 (-(f00+f11)/2):=by
  unfold ricciFirstBlock
  rw [hp]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [block] <;> ring
#print axioms actual_ricci_first_block
#print axioms actual_ricci_second_fibre22
#print axioms actual_ricci_second_fibre33
end AdS5CFT4.Gauge.TTTWard
