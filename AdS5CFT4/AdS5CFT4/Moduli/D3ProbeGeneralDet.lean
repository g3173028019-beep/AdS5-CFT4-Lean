import AdS5CFT4.Moduli.D3CoulombDilatonDBI

/-! Actual D3 probe in a warped parallel D3 metric, now for arbitrary
4×6 transverse derivative matrix, not restricted to one radial scalar,
constant magnetic field, or homogeneous velocity. Work in physical
Lorentz signature. The determinant is expanded exactly as a polynomial
in the squared gradient scaling. -/
noncomputable section
namespace AdS5CFT4.Moduli.ProbeGrad
open Matrix Finset
open scoped BigOperators
open CoulombDilaton (η sign)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Grad := Matrix (Fin 4) (Fin 6) ℝ
def gradGram(p:Grad):Mat:=p*pᵀ
def gradMixed(p:Grad):Mat:=η*gradGram p
def actualMetric(H s:ℝ)(p:Grad):Mat:=
    (Real.sqrt H)⁻¹ • η+((Real.sqrt H)*s^2) • gradGram p

theorem eta_double:η*η=(1:Mat):=by
  rw [η,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    by_cases e:i=0 <;>simp [Matrix.one_apply,sign,e]
  · simp [Matrix.one_apply,h]

theorem eta_det:η.det=(-1:ℝ):=by
  simp [η,Matrix.det_diagonal,Fin.prod_univ_succ,sign]

theorem actual_metric_factor {H:ℝ}(Hp:0<H)(s:ℝ)(p:Grad):
    actualMetric H s p=(Real.sqrt H)⁻¹ • (η*(1+(H*s^2) • gradMixed p)):=by
  rw [actualMetric,gradMixed,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,
    ←Matrix.mul_assoc,eta_double,Matrix.one_mul,smul_add,smul_smul]
  congr 1
  have S:=Real.sq_sqrt Hp.le
  have eq:(Real.sqrt H)⁻¹*(H*s^2)=Real.sqrt H*s^2:=by
    field_simp [(Real.sqrt_pos.2 Hp).ne']
    linear_combination -s^2*S
  rw [eq]

theorem actual_metric_det {H:ℝ}(Hp:0<H)(s:ℝ)(p:Grad):
    -(actualMetric H s p).det=(1+(H*s^2) • gradMixed p : Mat).det/H^2:=by
  rw [actual_metric_factor Hp,Matrix.det_smul,Matrix.det_mul,eta_det,Fintype.card_fin,inv_pow]
  rw [show (Real.sqrt H)^4 = ((Real.sqrt H)^2)^2 by ring,Real.sq_sqrt Hp.le]
  ring

/-- Sum of actual principal 3×3 minors. No spectral root or invertible
matrix assumptions are used. -/
def principalCubic(A:Mat):ℝ:=∑i:Fin 4,(A.submatrix i.succAbove i.succAbove).det

theorem exact_det_grad_polynomial(A:Mat)(t:ℝ):
    (1+t • A :Mat).det =
      1+t*A.trace+t^2*(A.trace^2-(A*A).trace)/2+t^3*principalCubic A+t^4*A.det:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,Matrix.det_succ_row_zero A,Fin.sum_univ_four]
  unfold principalCubic
  rw [Fin.sum_univ_four]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,
    Matrix.submatrix,Fin.succAbove,Fin.succ,Matrix.one_apply,
    Matrix.trace,Matrix.mul_apply]
  ring

#print axioms actual_metric_det
#print axioms exact_det_grad_polynomial
end AdS5CFT4.Moduli.ProbeGrad
