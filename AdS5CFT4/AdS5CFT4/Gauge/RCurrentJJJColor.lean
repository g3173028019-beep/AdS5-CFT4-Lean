import AdS5CFT4.Gauge.SO6HiggsKinetic
/-! Genuine mixed cubic coefficient of the original Yang–Mills
curvature-squared density, evaluated on a pure gauge leg D and two
transverse fields B,C. Work with complexified SO(6) matrices for a
single Fourier coefficient; no Hermitian products of distinct Fourier
momenta are taken. The real invariant metric is −Tr(XY)/2, matching
the checked physical skew-root gauge kinetic normalization. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix
open scoped BigOperators
abbrev MatC:=Matrix (Fin 6) (Fin 6) ℂ
def bracket(X Y:MatC):MatC:=X*Y-Y*X
def colorFactor(X Y Z:MatC):ℂ:=-(X*bracket Y Z).trace/2
theorem structure_trace_left(X Y Z:MatC):
    (X*bracket Z Y).trace=2*colorFactor X Y Z:=by
  unfold colorFactor bracket
  rw [show Z*Y-Y*Z= -(Y*Z-Z*Y) by abel,mul_neg,Matrix.trace_neg]
  ring
theorem structure_trace_right(X Y Z:MatC):
    (Y*bracket Z X).trace= -2*colorFactor X Y Z:=by
  unfold colorFactor bracket
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub]
  have E:(Y*(Z*X)).trace=(X*(Y*Z)).trace:=by
    rw [←Matrix.mul_assoc,Matrix.trace_mul_cycle,Matrix.mul_assoc]
  have H:(Y*(X*Z)).trace=(X*(Z*Y)).trace:=by
    rw [Matrix.trace_mul_comm Y,Matrix.mul_assoc]
  rw [E,H]
  ring

def polyCurvature(B C DB DC BC:MatC)(s t u:ℂ):MatC:=
  t•B+u•C+(s*t)•DB+(s*u)•DC+(t*u)•BC
/-- Signed amplitude polarization. Since F is at most quadratic in
the three source amplitudes, F² has degree at most four; this exact
odd projection extracts its s t u coefficient, with no higher odd
monomial able to contribute. The identity below is proved directly. -/
def mixedEight(f:ℂ→ℂ→ℂ→ℂ):ℂ:=
  (f 1 1 1+f 1 (-1) (-1)+f (-1) 1 (-1)+f (-1) (-1) 1
    -f (-1) 1 1-f 1 (-1) 1-f 1 1 (-1)-f (-1) (-1) (-1))/8
def euclideanYM(F:MatC):ℂ:=-(F*F).trace/8

private theorem signed_square_polynomial {R:Type*}[Ring R](B C P Q H:R):
    (B+C+P+Q+H)*(B+C+P+Q+H)+
    (-B-C-P-Q+H)*(-B-C-P-Q+H)+
    (B-C-P+Q-H)*(B-C-P+Q-H)+
    (-B+C+P-Q-H)*(-B+C+P-Q-H)-
    (B+C-P-Q+H)*(B+C-P-Q+H)-
    (-B+C-P+Q-H)*(-B+C-P+Q-H)-
    (B-C+P-Q-H)*(B-C+P-Q-H)-
    (-B-C+P+Q+H)*(-B-C+P+Q+H)=
      (8:ℕ)•(B*Q+Q*B+C*P+P*C):=by
  noncomm_ring

theorem actual_YM_cubic(B C DB DC BC:MatC):
    mixedEight (fun s t u=>euclideanYM (polyCurvature B C DB DC BC s t u))=
      -((B*DC).trace+(C*DB).trace)/4:=by
  have H:=congrArg Matrix.trace (signed_square_polynomial B C DB DC BC)
  simp only [Matrix.trace_add,Matrix.trace_sub] at H
  have N:( (8:ℕ)•(B*DC+DC*B+C*DB+DB*C)).trace=
      8*((B*DC).trace+(DC*B).trace+(C*DB).trace+(DB*C).trace):=by
    exact map_nsmul (Matrix.traceAddMonoidHom (Fin 6) ℂ) _ _ |>.trans (by simp [Matrix.trace_add,nsmul_eq_mul] <;> ring)
  rw [N,Matrix.trace_mul_comm DC B,Matrix.trace_mul_comm DB C] at H
  unfold mixedEight euclideanYM polyCurvature
  norm_num [one_smul,neg_one_smul,neg_mul,one_mul,mul_one,neg_neg]
  simp only [sub_eq_add_neg] at H ⊢
  linear_combination (-1/64:ℂ)*H
#print axioms structure_trace_left
#print axioms structure_trace_right
#print axioms actual_YM_cubic
end AdS5CFT4.Gauge.RCurrentJJJ
