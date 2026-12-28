import AdS5CFT4.SUSY.OTOCTraceReality
import AdS5CFT4.SUSY.OTOCTraceCap
/-! For genuine Hermitian probes the two thermal edges have the
same exact time-ordered Hilbert–Schmidt cap. The two edge squares
are related by actual cyclic trace and conjugate transpose. -/
noncomputable section
open BigOperators Matrix Complex
namespace AdS5CFT4.SUSY.OTOC
variable {J:Type*} [Fintype J] [DecidableEq J]

def edgePlusSym(d:TraceData J)(t:ℝ):Matrix J J ℂ:=Y d*(wave d t*d.V)*Y d

theorem actual_plus_sym(d:TraceData J)(t:ℝ):
    raw d ((t:ℂ)+(d.β/4:ℝ)*Complex.I)=Matrix.trace (edgePlusSym d t*edgePlusSym d t):=by
  rw [actual_edge_plus,edgePlus_matrix]
  have H₁:=trace_reverse_square d.V (Y d*Y d*wave d t)
  have H₂:=trace_reverse_square (Y d) (Y d*wave d t*d.V)
  unfold edgePlusSym
  calc
    _=Matrix.trace ((Y d*Y d*wave d t*d.V)*(Y d*Y d*wave d t*d.V)):=by
      simpa only [Matrix.mul_assoc] using H₁
    _=_:=by simpa only [Matrix.mul_assoc] using H₂

theorem actual_edge_adjoint(d:TraceData J)(hV:d.Vᴴ=d.V)(hW:d.Wᴴ=d.W)(t:ℝ):
    edgePlusSym d t=(edgeMinus d t)ᴴ:=by
  rw [edgeMinus_matrix]
  simp only [edgePlusSym,Matrix.conjTranspose_mul,Y_hermitian,hV,actual_wave_hermitian d hW t,
    Matrix.mul_assoc]

lemma hsSq_adjoint(A:Matrix J J ℂ):hsSq Aᴴ=hsSq A:=by
  unfold hsSq
  simp only [Matrix.conjTranspose_apply,norm_star]
  exact Finset.sum_comm

theorem actual_hermitian_plus_cap [Nonempty J](d:TraceData J)
    (hV:d.Vᴴ=d.V)(hW:d.Wᴴ=d.W)(t:ℝ):
    ‖physical d ((t:ℂ)+(d.β/4:ℝ)*Complex.I)‖≤minusCap d t:=by
  unfold physical minusCap
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (part_pos d),actual_plus_sym]
  have H:=actual_trace_square_bound (edgePlusSym d t)
  rw [actual_edge_adjoint d hV hW t,hsSq_adjoint] at H
  rw [actual_edge_adjoint d hV hW t]
  exact div_le_div_of_nonneg_right H (part_pos d).le

#print axioms actual_plus_sym
#print axioms actual_edge_adjoint
#print axioms actual_hermitian_plus_cap
end AdS5CFT4.SUSY.OTOC
