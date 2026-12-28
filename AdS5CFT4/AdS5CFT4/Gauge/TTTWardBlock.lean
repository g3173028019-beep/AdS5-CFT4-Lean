import AdS5CFT4.Gauge.TTTActualAction
/-! Genuine polarized Einstein vertex for two transverse tensor
modes shared by the same two-dimensional fibre. The remaining
two-dimensional plane carries the tracefree pure diffeomorphism.
All components are contracted in the original checked Einstein
Gamma-Gamma and radial trace vertex, not a scalar stress ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic Matrix
open scoped BigOperators

def block(a b f:ℝ):M:=!![a,b,0,0;b,-a,0,0;0,0,f,0;0,0,0,-f]
def grad(a0 a1 b0 b1 f0 f1:ℝ):I→M:=![block a0 b0 f0,block a1 b1 f1,0,0]
def rowC(a b f a0 a1 b0 b1 f0 f1:ℝ):M:=
  !![-a*f0^2/2+a0*b*b0/2+a0*f*f0/2-a1*b*b1/2-a1*f*f1/2+b*b0*b1+b0*f*f1,
    -a0*b*b0/2+a1*b*b1/2-b*b0*b1-b*f0*f1/2,0,0;
    -a0*b*b0/2+a1*b*b1/2-b*b0*b1-b*f0*f1/2,
    a*f1^2/2+a0*b*b0/2+a0*f*f0/2-a1*b*b1/2-a1*f*f1/2+b*b0*b1+b1*f*f0,0,0;
    0,0,-a*a0*f0/2-a*a1*f1/2+a*f0^2/2-a*f1^2/2-b*b0*f0/2-b*b1*f1/2+
      b*f0*f1+f*f0^2/2+f*f1^2/2,0;
    0,0,0,a*a0*f0/2+a*a1*f1/2+a*f0^2/2-a*f1^2/2+b*b0*f0/2+b*b1*f1/2+
      b*f0*f1-f*f0^2/2-f*f1^2/2]

theorem block_trace(a b f:ℝ):(block a b f).trace=0:=by
  simp [block,Matrix.trace,Fin.sum_univ_four]
theorem block_symm(a b f:ℝ):(block a b f)ᵀ=block a b f:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [block]

set_option maxHeartbeats 1400000 in
theorem actual_cubic_rows(a b f a0 a1 b0 b1 f0 f1:ℝ)(i j:I):
    (∑k:I,∑l:I,tangentCell1 (block a b f) (grad a0 a1 b0 b1 f0 f1) i j k l)=
      rowC a b f a0 a1 b0 b1 f0 f1 i j:=by
  fin_cases i <;> fin_cases j <;>
    norm_num [tangentCell1,gammaPair,gammaPair1,gamma1,lowerGamma,
      block,grad,rowC,Fin.sum_univ_four,Matrix.one_apply] <;> ring

theorem actual_tangent_cubic(a b f a0 a1 b0 b1 f0 f1:ℝ):
    tangentCubic (block a b f) (grad a0 a1 b0 b1 f0 f1)=
      a*(f0^2-f1^2)/2+b*f0*f1+f*((a0+b1)*f0+(b0-a1)*f1):=by
  unfold tangentCubic
  simp_rw [actual_cubic_rows]
  norm_num [rowC,Fin.sum_univ_four]
  ring

theorem actual_radial_cubic_zero(a b f fr:ℝ):
    (((block a b f)*(block 0 0 fr))*(block 0 0 fr)).trace=0:=by
  norm_num [Matrix.trace,block,Matrix.mul_apply,Fin.sum_univ_four]

theorem actual_full_cubic(a b f a0 a1 b0 b1 f0 f1 fr:ℝ):
    cubicVertex (block a b f) (block 0 0 fr) (grad a0 a1 b0 b1 f0 f1)=
      a*(f0^2-f1^2)/2+b*f0*f1+f*((a0+b1)*f0+(b0-a1)*f1):=by
  unfold cubicVertex
  rw [actual_radial_cubic_zero,actual_tangent_cubic]
  ring
#print axioms actual_cubic_rows
#print axioms actual_full_cubic
end AdS5CFT4.Gauge.TTTWard
