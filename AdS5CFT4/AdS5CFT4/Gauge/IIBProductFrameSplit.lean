import AdS5CFT4.Gauge.IIBOrientedFrame
/-! Actual covariant rank-two tensor frame contraction on the arbitrary
product, split directly as the finite component sum rather than
elaborating an enormous concrete ten-by-ten matrix product. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Matrix Real
open scoped BigOperators
set_option maxRecDepth 3000

theorem pull_apply(E R:M)(i j:I):
    pull E R i j=∑k:I,∑l:I,E k i*R k l*E l j:=by
  unfold pull
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

def frameProductRicci(A B:Patch)(x:XX)(E F:M):MM:=
  fun i j=>∑k:J,∑l:J,block E F k i*productRicci A B x k l*block E F l j

theorem actual_frame_split(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)(E F:M):
    frameProductRicci A B x E F=block (pull E (ricci A x.1)) (pull F (ricci B x.2)):=by
  ext i j
  unfold frameProductRicci
  simp_rw [actual_product_Ricci A B x ha hb,Fintype.sum_sum_type]
  cases i <;>cases j <;>simp [block]
  · exact (pull_apply E (Matrix.of (ricci A x.1)) _ _).symm
  · exact (pull_apply F (Matrix.of (ricci B x.2)) _ _).symm

#print axioms pull_apply
#print axioms actual_frame_split
end AdS5CFT4.Gauge.IIBProduct
