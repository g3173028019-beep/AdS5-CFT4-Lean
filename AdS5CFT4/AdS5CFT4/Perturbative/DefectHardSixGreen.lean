import AdS5CFT4.Perturbative.DefectHardSixRegular

/-! Actual radial massive hard scalar Green function at every
positive tangential momentum. Both pieces solve the independent
m²=6 normal operator, have exact diagonal match and derivative
jump −1 with physical regular/decaying boundary modes. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectCorrelator.HardSix
open Real Set Filter
open scoped Topology

def left(p a z:ℝ):ℝ:=regular (p*z)*decay (p*a)/(2*p)
def right(p a z:ℝ):ℝ:=regular (p*a)*decay (p*z)/(2*p)
def green(p a z:ℝ):ℝ:=if z≤a then left p a z else right p a z

def leftSlope(p a z:ℝ):ℝ:=regularD (p*z)*decay (p*a)/2
def rightSlope(p a z:ℝ):ℝ:=regular (p*a)*decayD (p*z)/2

theorem left_jet(p a z:ℝ)(P:0<p)(Z:0<z):HasDerivAt (left p a) (leftSlope p a z) z:=by
  have A:HasDerivAt (fun z:ℝ=>p*z) p z:=by simpa using (hasDerivAt_id z).const_mul p
  have B:HasDerivAt (fun z:ℝ=>regular (p*z)) (regularD (p*z)*p) z:=(regular_jet _ (mul_pos P Z)).comp z A
  convert (B.mul_const (decay (p*a))).div_const (2*p) using 1
  · rfl
  · unfold leftSlope
    field_simp [P.ne']

theorem right_jet(p a z:ℝ)(P:0<p)(Z:0<z):HasDerivAt (right p a) (rightSlope p a z) z:=by
  have A:HasDerivAt (fun z:ℝ=>p*z) p z:=by simpa using (hasDerivAt_id z).const_mul p
  have B:HasDerivAt (fun z:ℝ=>decay (p*z)) (decayD (p*z)*p) z:=(decay_jet _ (mul_pos P Z)).comp z A
  convert (B.const_mul (regular (p*a))).div_const (2*p) using 1
  · rfl
  · unfold rightSlope
    field_simp [P.ne']

theorem left_equation(p a z:ℝ)(P:0<p)(Z:0<z):
    HasDerivAt (leftSlope p a) ((p^2+6/z^2)*left p a z) z:=by
  have A:HasDerivAt (fun z:ℝ=>p*z) p z:=by simpa using (hasDerivAt_id z).const_mul p
  have B:HasDerivAt (fun z:ℝ=>regularD (p*z)) (((1+6/(p*z)^2)*regular (p*z))*p) z:=
    (regular_second _ (mul_pos P Z)).comp z A
  convert (B.mul_const (decay (p*a))).div_const 2 using 1
  · rfl
  · unfold left
    field_simp [P.ne',Z.ne'] <;>ring

theorem right_equation(p a z:ℝ)(P:0<p)(Z:0<z):
    HasDerivAt (rightSlope p a) ((p^2+6/z^2)*right p a z) z:=by
  have A:HasDerivAt (fun z:ℝ=>p*z) p z:=by simpa using (hasDerivAt_id z).const_mul p
  have B:HasDerivAt (fun z:ℝ=>decayD (p*z)) (((1+6/(p*z)^2)*decay (p*z))*p) z:=
    (decay_second _ (mul_pos P Z)).comp z A
  convert (B.const_mul (regular (p*a))).div_const 2 using 1
  · rfl
  · unfold right
    field_simp [P.ne',Z.ne'] <;>ring

theorem actual_diagonal(p a:ℝ):left p a a=right p a a:=rfl

theorem actual_jump(p a:ℝ)(P:0<p)(A:0<a):
    rightSlope p a a-leftSlope p a a= -1:=by
  unfold rightSlope leftSlope
  linarith [Wronskian (p*a) (mul_pos P A)]

theorem green_positive(p a z:ℝ)(P:0<p)(A:0<a)(Z:0<z):0<green p a z:=by
  unfold green left right
  split
  · exact div_pos (mul_pos (regular_positive _ (mul_pos P Z)) (decay_positive _ (mul_pos P A))) (by positivity)
  · exact div_pos (mul_pos (regular_positive _ (mul_pos P A)) (decay_positive _ (mul_pos P Z))) (by positivity)

theorem decay_at_infinity:Tendsto decay atTop (𝓝 0):=by
  have E:=tendsto_exp_neg_atTop_nhds_zero
  have I:=tendsto_inv_atTop_zero (𝕜:=ℝ)
  have V:(fun x:ℝ=>1+3/x+3/x^2) = (fun x:ℝ=>1+3*x⁻¹+3*(x⁻¹)^2):=by funext x;simp only [div_eq_mul_inv,inv_pow]
  have F:Tendsto (fun x:ℝ=>1+3/x+3/x^2) atTop (𝓝 1):=by
    rw [V]
    convert ((((I.const_mul (3:ℝ)).const_add 1).add ((I.pow 2).const_mul 3))) using 1 <;>norm_num
  have H:=E.mul F
  unfold decay mode
  convert H using 1
  · funext x
    simp only [neg_one_mul]
    congr 1
    ring
  · norm_num

#print axioms left_equation
#print axioms right_equation
#print axioms actual_jump
#print axioms decay_at_infinity
end AdS5CFT4.Perturbative.DefectCorrelator.HardSix
