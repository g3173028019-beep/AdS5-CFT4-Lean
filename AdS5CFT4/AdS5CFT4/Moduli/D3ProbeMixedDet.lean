import AdS5CFT4.Moduli.D3ProbeGeneralDet
/-! D3 worldvolume with simultaneous arbitrary electromagnetic
two-form and six transverse gradients. Keep the original
Lorentzian four-matrix determinant. The mixed term is
computed from the original entries, not a conjectured
completion of separate pure F and scalar invariants. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeGrad
open Matrix Finset
open scoped BigOperators
open CoulombDilaton (η sign)
def fieldMixed(F:Mat):Mat:=η*F
def mixedKinetic(B C:Mat):ℝ:=B.trace-(C*C).trace/2
def mixedDetQuartic(B C:Mat):ℝ:=
  (B.trace^2-(B*B).trace)/2-B.trace*(C*C).trace/2+(C*C*B).trace+C.det
def mixedDetSextic(B C:Mat):ℝ:=
  (1+C+B:Mat).det-1-mixedKinetic B C-mixedDetQuartic B C-B.det
def mixedPoly(B C:Mat)(s:ℝ):ℝ:=
  1+mixedKinetic B C*s^2+mixedDetQuartic B C*s^4+
  mixedDetSextic B C*s^6+B.det*s^8
/-- The normalized matrix is the literal one obtained on factoring
out the old induced metric's warp H^(-1/2) and Lorentz metric. -/
def actualMixedMetric(H s:ℝ)(p:Grad)(F:Mat):Mat:=
    actualMetric H s p+s • F
theorem factor_mixed_metric {H:ℝ}(Hp:0<H)(s:ℝ)(p:Grad)(F:Mat):
    actualMixedMetric H s p F=(Real.sqrt H)⁻¹ •
      (η*(1+(Real.sqrt H*s) • fieldMixed F+(H*s^2) • gradMixed p)):=by
  rw [actualMixedMetric,actual_metric_factor Hp]
  have e:η*(1+(Real.sqrt H*s) • fieldMixed F+(H*s^2) • gradMixed p)=
      η*(1+(H*s^2) • gradMixed p)+(Real.sqrt H*s) • F:=by
    simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,fieldMixed,←Matrix.mul_assoc,eta_double,Matrix.one_mul]
    abel
  rw [e,smul_add,smul_smul]
  rw [show (Real.sqrt H)⁻¹*(Real.sqrt H*s)=s by field_simp [(Real.sqrt_pos.mpr Hp).ne']]
theorem actual_mixed_metric_det {H:ℝ}(Hp:0<H)(s:ℝ)(p:Grad)(F:Mat):
    -(actualMixedMetric H s p F).det=
      (1+(Real.sqrt H*s) • fieldMixed F+(H*s^2) • gradMixed p:Mat).det/H^2:=by
  rw [factor_mixed_metric Hp,Matrix.det_smul,Matrix.det_mul,eta_det,Fintype.card_fin,inv_pow]
  rw [show (Real.sqrt H)^4=((Real.sqrt H)^2)^2 by ring,Real.sq_sqrt Hp.le]
  ring
theorem grad_gram_symm(p:Grad):∀i j,gradGram p j i=gradGram p i j:=by
  intro i j
  unfold gradGram
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring
def minorThree(A:Mat)(i j k:Fin 4):ℝ:=
    A 1 i*(A 2 j*A 3 k-A 2 k*A 3 j)-
    A 1 j*(A 2 i*A 3 k-A 2 k*A 3 i)+
    A 1 k*(A 2 i*A 3 j-A 2 j*A 3 i)
theorem actual_four_det(A:Mat):
    A.det=A 0 0*minorThree A 1 2 3-A 0 1*minorThree A 0 2 3+
      A 0 2*minorThree A 0 1 3-A 0 3*minorThree A 0 1 2:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ,minorThree]
  ring
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem determinant_mixed_polynomial(S F:Mat)(hs:∀i j,S j i=S i j)
    (hf:∀i j,F j i= -F i j)(s:ℝ):
    (1+s • (η*F)+s^2 • (η*S):Mat).det=mixedPoly (η*S) (η*F) s:=by
  have h00:F 0 0=0:=by linarith [hf 0 0]
  have h11:F 1 1=0:=by linarith [hf 1 1]
  have h22:F 2 2=0:=by linarith [hf 2 2]
  have h33:F 3 3=0:=by linarith [hf 3 3]
  unfold mixedPoly mixedDetSextic mixedKinetic mixedDetQuartic
  simp only [actual_four_det,minorThree]
  simp [Fin.sum_univ_four,Matrix.diagonal_mul,
    Matrix.trace,Matrix.mul_apply,η,sign,Matrix.diagonal_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    hs 0 1,hs 0 2,hs 0 3,hs 1 2,hs 1 3,hs 2 3,
    hf 0 1,hf 0 2,hf 0 3,hf 1 2,hf 1 3,hf 2 3,h00,h11,h22,h33]
  ring
theorem actual_mixed_poly {H:ℝ}(Hp:0<H)(s:ℝ)(p:Grad)(F:Mat)(hf:∀i j,F j i= -F i j):
    -(actualMixedMetric H s p F).det=mixedPoly (gradMixed p) (fieldMixed F) (Real.sqrt H*s)/H^2:=by
  rw [actual_mixed_metric_det Hp]
  rw [show H*s^2=(Real.sqrt H*s)^2 by rw [mul_pow,Real.sq_sqrt Hp.le]]
  rw [fieldMixed,gradMixed,determinant_mixed_polynomial _ _ (grad_gram_symm p) hf]
#print axioms actual_mixed_metric_det
#print axioms determinant_mixed_polynomial
#print axioms actual_mixed_poly
end AdS5CFT4.Moduli.ProbeGrad
