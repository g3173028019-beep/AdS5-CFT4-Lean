import AdS5CFT4.SUSY.OTOCTraceEdges
/-! The genuine finite-matrix Cauchy–Schwarz edge bound, not a
large-color factorization estimate. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.OTOC
set_option backward.isDefEq.respectTransparency false
variable {J:Type*} [Fintype J] [DecidableEq J]

def hsSq(A:Matrix J J ℂ):ℝ:=∑i:J,∑j:J,‖A i j‖^2

theorem actual_trace_square_bound(A:Matrix J J ℂ):‖Matrix.trace (A*A)‖≤hsSq A:=by
  rw [trace_read]
  calc
    ‖∑i:J,∑j:J,A i j*A j i‖≤∑i:J,‖∑j:J,A i j*A j i‖:=norm_sum_le _ _
    _ ≤ ∑i:J,∑j:J,‖A i j*A j i‖:=Finset.sum_le_sum fun _ _=>norm_sum_le _ _
    _ ≤ ∑i:J,∑j:J,(‖A i j‖^2+‖A j i‖^2)/2:=by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      nlinarith [sq_nonneg (‖A i j‖-‖A j i‖)]
    _=hsSq A:=by
      simp only [ div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,hsSq]
      have H:(∑i:J,∑j:J,‖A j i‖^2)=∑i:J,∑j:J,‖A i j‖^2:=Finset.sum_comm
      rw [H]
      ring

def plusCap(d:TraceData J)(t:ℝ):ℝ:= hsSq (edgePlus d t)/part d
def minusCap(d:TraceData J)(t:ℝ):ℝ:=hsSq (edgeMinus d t)/part d

theorem actual_plus_cap [Nonempty J](d:TraceData J)(t:ℝ):
    ‖physical d ((t:ℂ)+(d.β/4:ℝ)*Complex.I)‖≤plusCap d t:=by
  unfold physical plusCap
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (part_pos d),actual_edge_plus]
  exact div_le_div_of_nonneg_right (actual_trace_square_bound _) (part_pos d).le
theorem actual_minus_cap [Nonempty J](d:TraceData J)(t:ℝ):
    ‖physical d ((t:ℂ)-(d.β/4:ℝ)*Complex.I)‖≤minusCap d t:=by
  unfold physical minusCap
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (part_pos d),actual_edge_minus]
  exact div_le_div_of_nonneg_right (actual_trace_square_bound _) (part_pos d).le

#print axioms actual_trace_square_bound
#print axioms actual_plus_cap
#print axioms actual_minus_cap
end AdS5CFT4.SUSY.OTOC
