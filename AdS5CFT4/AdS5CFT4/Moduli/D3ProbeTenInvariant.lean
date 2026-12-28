import AdS5CFT4.Moduli.D3ProbeMixedQuartic
/-! The genuine dimensionally reduced ten-coordinate two-form:
F_{μν}, F_{μI}=∂μ X_I and F_{IJ}=0 on the Abelian Coulomb branch.
Its Lorentz contraction reproduces the entire mixed DBI quartic
rather than assigning the cross term an independent coefficient. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeGrad
open Matrix
open CoulombDilaton (η sign)
abbrev InternalMat := Matrix (Fin 6) (Fin 6) ℝ
abbrev OppGrad := Matrix (Fin 6) (Fin 4) ℝ
abbrev TenMat := Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ
def tenLower(F:Mat)(p:Grad):TenMat:=fromBlocks F p (-pᵀ) 0
def tenInverse:TenMat:=fromBlocks η 0 0 1
def tenMixed(F:Mat)(p:Grad):TenMat:=tenInverse*tenLower F p
def tenQuarticInvariant(F:Mat)(p:Grad):ℝ:=
  (tenMixed F p*tenMixed F p*tenMixed F p*tenMixed F p).trace-
     (tenMixed F p*tenMixed F p).trace^2/4
theorem actual_ten_mixed(F:Mat)(p:Grad):
    tenMixed F p=fromBlocks (fieldMixed F) (η*p) (-pᵀ) 0:=by
  unfold tenMixed tenInverse tenLower fieldMixed
  simp [Matrix.fromBlocks_multiply]
theorem physical_ten_skew(F:Mat)(p:Grad)(hf:∀i j,F j i= -F i j)(i j:Fin 4 ⊕ Fin 6):
    tenLower F p j i= -tenLower F p i j:=by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hf i j
    | inr j => change -p i j= -p i j; rfl
  | inr i =>
    cases j with
    | inl j => change p j i= -(-p j i); ring
    | inr j => change (0:ℝ)= -0; ring
theorem physical_ten_inverse:tenInverse*tenInverse=1:=by
  rw [tenInverse,Matrix.fromBlocks_multiply,eta_double]
  simp only [zero_mul,mul_zero,add_zero,zero_add,one_mul]
  ext i j
  cases i <;>cases j <;>simp [Matrix.fromBlocks,Matrix.one_apply]
def blockK(C:Mat)(X:Grad)(Y:OppGrad):TenMat:=fromBlocks C X (-Y) 0
theorem blockK_square(C:Mat)(X:Grad)(Y:OppGrad):
    blockK C X Y*blockK C X Y=fromBlocks (C*C-X*Y) (C*X) (-(Y*C)) (-(Y*X)):=by
  unfold blockK
  rw [Matrix.fromBlocks_multiply]
  simp [sub_eq_add_neg]
theorem blockK_trace_square(C:Mat)(X:Grad)(Y:OppGrad):
    (blockK C X Y*blockK C X Y).trace=(C*C).trace-2*(X*Y).trace:=by
  rw [blockK_square,Matrix.trace_fromBlocks,Matrix.trace_sub,Matrix.trace_neg,
    Matrix.trace_mul_comm Y X]
  ring
theorem trace_upper_square(C B:Mat):
    ((C*C-B)*(C*C-B)).trace=(C*C*C*C).trace-2*(C*C*B).trace+(B*B).trace:=by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_comm B (C*C)]
  simp only [Matrix.mul_assoc]
  ring
theorem trace_rect_twice(C:Mat)(X:Grad)(Y:OppGrad):
    ((C*X)*(Y*C)).trace=(C*C*(X*Y)).trace:=by
  calc
    _=(C*X*Y*C).trace:=by simp only [Matrix.mul_assoc]
    _=(C*(C*X*Y)).trace:=Matrix.trace_mul_comm _ _
    _=_:=by simp only [Matrix.mul_assoc]
theorem trace_rect_square(X:Grad)(Y:OppGrad):
    ((Y*X)*(Y*X)).trace=((X*Y)*(X*Y)).trace:=by
  calc
    _=(Y*(X*Y*X)).trace:=by simp only [Matrix.mul_assoc]
    _=(X*Y*X*Y).trace:=Matrix.trace_mul_comm _ _
    _=_:=by simp only [Matrix.mul_assoc]
theorem blockK_trace_four(C:Mat)(X:Grad)(Y:OppGrad):
    (blockK C X Y*blockK C X Y*blockK C X Y*blockK C X Y).trace=
      (C*C*C*C).trace-4*(C*C*(X*Y)).trace+2*((X*Y)*(X*Y)).trace:=by
  rw [show blockK C X Y*blockK C X Y*blockK C X Y*blockK C X Y=
      (blockK C X Y*blockK C X Y)*(blockK C X Y*blockK C X Y) by simp only [Matrix.mul_assoc],
    blockK_square,Matrix.fromBlocks_multiply,Matrix.trace_fromBlocks]
  simp only [Matrix.trace_add,Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.trace_neg]
  rw [trace_upper_square,trace_rect_twice,Matrix.trace_mul_comm (Y*C) (C*X),trace_rect_twice,trace_rect_square]
  ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem actual_field_trace4(F:Mat)(hf:∀i j,F j i= -F i j):
    (fieldMixed F*fieldMixed F*fieldMixed F*fieldMixed F).trace=
      ((fieldMixed F*fieldMixed F).trace)^2/2-4*(fieldMixed F).det:=by
  have h00:F 0 0=0:=by linarith [hf 0 0]
  have h11:F 1 1=0:=by linarith [hf 1 1]
  have h22:F 2 2=0:=by linarith [hf 2 2]
  have h33:F 3 3=0:=by linarith [hf 3 3]
  unfold fieldMixed
  rw [actual_four_det]
  unfold minorThree
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,η,sign,Matrix.diagonal_apply,
    hf 0 1,hf 0 2,hf 0 3,hf 1 2,hf 1 3,hf 2 3,h00,h11,h22,h33]
  ring
theorem actual_ten_trace2(F:Mat)(p:Grad):
    (tenMixed F p*tenMixed F p).trace=(fieldMixed F*fieldMixed F).trace-2*(gradMixed p).trace:=by
  rw [actual_ten_mixed]
  change (blockK (fieldMixed F) (η*p) pᵀ*blockK (fieldMixed F) (η*p) pᵀ).trace=_
  rw [blockK_trace_square]
  unfold gradMixed gradGram
  rw [Matrix.mul_assoc]
theorem actual_ten_trace4(F:Mat)(p:Grad):
    (tenMixed F p*tenMixed F p*tenMixed F p*tenMixed F p).trace=
      (fieldMixed F*fieldMixed F*fieldMixed F*fieldMixed F).trace-
        4*(fieldMixed F*fieldMixed F*gradMixed p).trace+2*(gradMixed p*gradMixed p).trace:=by
  rw [actual_ten_mixed]
  change (blockK (fieldMixed F) (η*p) pᵀ*blockK (fieldMixed F) (η*p) pᵀ*
    blockK (fieldMixed F) (η*p) pᵀ*blockK (fieldMixed F) (η*p) pᵀ).trace=_
  rw [blockK_trace_four]
  unfold gradMixed gradGram
  simp only [Matrix.mul_assoc]
theorem actual_dimensional_reduction_quartic(F:Mat)(p:Grad)(hf:∀i j,F j i= -F i j):
    mixedInvariant (gradMixed p) (fieldMixed F)=tenQuarticInvariant F p:=by
  unfold tenQuarticInvariant
  rw [actual_ten_trace2,actual_ten_trace4,actual_field_trace4 F hf,expanded_mixed_invariant]
  ring
#print axioms actual_ten_mixed
#print axioms physical_ten_skew
#print axioms actual_dimensional_reduction_quartic
end AdS5CFT4.Moduli.ProbeGrad
