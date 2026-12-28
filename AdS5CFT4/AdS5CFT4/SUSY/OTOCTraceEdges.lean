import AdS5CFT4.SUSY.OTOCTraceData
/-! The exact two thermal edges of the original OTOC. The imaginary
time displacement transforms the actual W matrix entry by a ratio
of quarter-Boltzmann weights; no factorization is used. -/
noncomputable section
open BigOperators Matrix Complex
namespace AdS5CFT4.SUSY.OTOC
variable {J:Type*} [Fintype J] [DecidableEq J]

theorem actual_wave_plus(d:TraceData J)(t:ℝ)(i j:J):
    wave d ((t:ℂ)+(d.β/4:ℝ)*Complex.I) i j=
      (y d i/y d j)*wave d t i j:=by
  have H:Complex.I*((t:ℂ)+(d.β/4:ℝ)*Complex.I)*((d.E i-d.E j:ℝ):ℂ)=
    Complex.I*(t:ℂ)*((d.E i-d.E j:ℝ):ℂ)+
       (-(d.β:ℂ)*(d.E i:ℂ)/4-(-(d.β:ℂ)*(d.E j:ℂ)/4)):=by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  simp only [wave,H,Complex.exp_add,Complex.exp_sub,y]
  ring

theorem actual_wave_minus(d:TraceData J)(t:ℝ)(i j:J):
    wave d ((t:ℂ)-(d.β/4:ℝ)*Complex.I) i j=
      (y d j/y d i)*wave d t i j:=by
  have H:Complex.I*((t:ℂ)-(d.β/4:ℝ)*Complex.I)*((d.E i-d.E j:ℝ):ℂ)=
    Complex.I*(t:ℂ)*((d.E i-d.E j:ℝ):ℂ)+
       (-(d.β:ℂ)*(d.E j:ℂ)/4-(-(d.β:ℂ)*(d.E i:ℂ)/4)):=by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  simp only [wave,H,Complex.exp_add,Complex.exp_sub,y]
  ring

def edgePlus(d:TraceData J)(t:ℝ):Matrix J J ℂ:=fun i j=>
  ∑k:J,d.V i k*y d k^2*wave d t k j
def edgeMinus(d:TraceData J)(t:ℝ):Matrix J J ℂ:=fun i j=>
  y d i*(∑k:J,d.V i k*wave d t k j)*y d j

lemma edgePlus_matrix(d:TraceData J)(t:ℝ):edgePlus d t=d.V*Y d*Y d*wave d t:=by
  ext i j
  rw [Matrix.mul_apply]
  simp only [edgePlus,Y,Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro k hk
  ring
lemma edgeMinus_matrix(d:TraceData J)(t:ℝ):edgeMinus d t=Y d*(d.V*wave d t)*Y d:=by
  ext i j
  unfold Y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl

lemma actual_block_plus(d:TraceData J)(t:ℝ)(i j:J):
    block d ((t:ℂ)+(d.β/4:ℝ)*Complex.I) i j=(y d i/y d j)*edgePlus d t i j:=by
  unfold block edgePlus
  simp only [actual_wave_plus,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma actual_block_minus(d:TraceData J)(t:ℝ)(i j:J):
    block d ((t:ℂ)-(d.β/4:ℝ)*Complex.I) i j=edgeMinus d t i j:=by
  unfold block edgeMinus
  simp only [actual_wave_minus,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  field_simp [y_nonzero] <;>ring

theorem actual_edge_plus(d:TraceData J)(t:ℝ):
    raw d ((t:ℂ)+(d.β/4:ℝ)*Complex.I)=Matrix.trace (edgePlus d t*edgePlus d t):=by
  unfold raw
  rw [trace_read,trace_read]
  simp only [actual_block_plus]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [y_nonzero]

theorem actual_edge_minus(d:TraceData J)(t:ℝ):
    raw d ((t:ℂ)-(d.β/4:ℝ)*Complex.I)=Matrix.trace (edgeMinus d t*edgeMinus d t):=by
  unfold raw
  simp only [trace_read,actual_block_minus]

#print axioms actual_edge_plus
#print axioms actual_edge_minus
#print axioms edgePlus_matrix
#print axioms edgeMinus_matrix
end AdS5CFT4.SUSY.OTOC
