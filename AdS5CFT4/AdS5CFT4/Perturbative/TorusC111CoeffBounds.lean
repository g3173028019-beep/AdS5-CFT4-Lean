import AdS5CFT4.Perturbative.TorusC111CoeffDerivative
/-! Uniform pointwise first and second derivative bounds at
positive imaginary part. Crucially the constants do not depend
on the integer momentum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real

theorem coeff_nonneg(m n x y:ℝ)(hy:0<y):0≤coeffXY m n x y:=by
  unfold coeffXY realD
  positivity

theorem coeff_scaled_abs_bounds(m n x y:ℝ)(hy:0<y)(H:0<realD m n x y):
    y*|coeffX m n x y|≤coeffXY m n x y ∧
    y*|coeffY m n x y|≤coeffXY m n x y ∧
    y^2*|coeffXX m n x y|≤10*coeffXY m n x y ∧
    y^2*|coeffYY m n x y|≤14*coeffXY m n x y:=by
  let U:=m*x+n
  let V:=m*y
  let D:=realD m n x y
  let G:=coeffXY m n x y
  have DP:0<D:=H
  have G0:0≤G:=coeff_nonneg m n x y hy
  have E:D=U^2+V^2:=rfl
  have UX:0≤U^2/D:=div_nonneg (sq_nonneg _) DP.le
  have VY:0≤V^2/D:=div_nonneg (sq_nonneg _) DP.le
  have U1:U^2/D≤1:=(div_le_one DP).2 (by rw [E];nlinarith [sq_nonneg V])
  have V1:V^2/D≤1:=(div_le_one DP).2 (by rw [E];nlinarith [sq_nonneg U])
  have XY:|-2*U*V|≤D:=abs_le.mpr ⟨by rw [E];nlinarith [sq_nonneg (U-V)],
    by rw [E];nlinarith [sq_nonneg (U+V)]⟩
  have YY:|U^2-V^2|≤D:=abs_le.mpr ⟨by rw [E];nlinarith [sq_nonneg U],
    by rw [E];nlinarith [sq_nonneg V]⟩
  have Xeq:y*coeffX m n x y=(-2*U*V/D)*G:=by unfold coeffX G coeffXY U V D;ring
  have Yeq:y*coeffY m n x y=((U^2-V^2)/D)*G:=by
    unfold coeffY G coeffXY U V D
    field_simp [Real.pi_ne_zero,H.ne']
    unfold realD
    ring
  have XXeq:y^2*coeffXX m n x y=(-2*(V^2/D)+8*(V^2/D)*(U^2/D))*G:=by
    unfold coeffXX G coeffXY U V D
    ring
  have YYeq:y^2*coeffYY m n x y=(-6*(V^2/D)+8*(V^2/D)*(V^2/D))*G:=by
    unfold coeffYY G coeffXY V D
    ring
  have C1:|(-2*(V^2/D)+8*(V^2/D)*(U^2/D))|≤10:=by
    have P:0≤(V^2/D)*(U^2/D):=mul_nonneg VY UX
    have Q:(V^2/D)*(U^2/D)≤1:=mul_le_one₀ V1 UX U1
    apply abs_le.mpr
    constructor <;> linarith
  have C2:|(-6*(V^2/D)+8*(V^2/D)*(V^2/D))|≤14:=by
    have P:0≤(V^2/D)*(V^2/D):=mul_nonneg VY VY
    have Q:(V^2/D)*(V^2/D)≤1:=mul_le_one₀ V1 VY V1
    apply abs_le.mpr
    constructor <;> linarith
  refine ⟨?_,?_,?_,?_⟩
  · change y*|coeffX m n x y|≤G
    rw [show y*|coeffX m n x y|=|y*coeffX m n x y| by rw [abs_mul,abs_of_nonneg hy.le],
      Xeq,abs_mul,abs_div,abs_of_nonneg DP.le,abs_of_nonneg G0]
    exact (mul_le_mul_of_nonneg_right ((div_le_one DP).2 XY) G0).trans_eq (one_mul G)
  · change y*|coeffY m n x y|≤G
    rw [show y*|coeffY m n x y|=|y*coeffY m n x y| by rw [abs_mul,abs_of_nonneg hy.le],
      Yeq,abs_mul,abs_div,abs_of_nonneg DP.le,abs_of_nonneg G0]
    exact (mul_le_mul_of_nonneg_right ((div_le_one DP).2 YY) G0).trans_eq (one_mul G)
  · change y^2*|coeffXX m n x y|≤10*G
    rw [←abs_of_nonneg (sq_nonneg y),←abs_mul,XXeq,abs_mul,abs_of_nonneg G0]
    exact mul_le_mul_of_nonneg_right C1 G0
  · change y^2*|coeffYY m n x y|≤14*G
    rw [←abs_of_nonneg (sq_nonneg y),←abs_mul,YYeq,abs_mul,abs_of_nonneg G0]
    exact mul_le_mul_of_nonneg_right C2 G0

#print axioms coeff_scaled_abs_bounds
end AdS5CFT4.Perturbative.Torus
