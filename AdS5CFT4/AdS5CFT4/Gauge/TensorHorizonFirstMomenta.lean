import AdS5CFT4.Gauge.TensorHorizonActualRadial
/-! First two imaginary local momenta in true thermal units.
These explicit roots are strictly off the real momentum axis; no
unstable physical real-momentum mode is thereby asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex Real
theorem negative_square_roots (k:ℂ) {a:ℝ} (p:0<a):
    k^2= -(a:ℂ) ↔ k=I*(Real.sqrt a:ℂ) ∨ k= -I*(Real.sqrt a:ℂ):=by
  have A:(Real.sqrt a:ℂ)^2=(a:ℂ):=by exact_mod_cast Real.sq_sqrt p.le
  have B:(I*(Real.sqrt a:ℂ))^2= -(a:ℂ):=by rw [mul_pow,I_sq,A];ring
  have C:k^2+(a:ℂ)=(k-I*(Real.sqrt a:ℂ))*(k-(-I*(Real.sqrt a:ℂ))):=by linear_combination B
  have D:k^2= -(a:ℂ)↔k^2+(a:ℂ)=0:=by constructor<;>intro h<;>linear_combination h
  rw [D,C,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem first_momentum_roots (k:ℂ):(hMatrix 1 (k^2)).det=0↔
    k=I*(Real.sqrt 6:ℂ) ∨ k= -I*(Real.sqrt 6:ℂ):=by
  rw [level_one_root]
  exact negative_square_roots k (a:=6) (by norm_num)
theorem second_momentum_magnitudes :
    0<12-4*Real.sqrt 3 ∧ 0<12+4*Real.sqrt 3:=by
  have A:=Real.sqrt_nonneg 3
  have B:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  constructor<;>nlinarith
theorem second_momentum_roots (k:ℂ):(hMatrix 2 (k^2)).det=0↔
    (k=I*(Real.sqrt (12-4*Real.sqrt 3):ℂ) ∨ k= -I*(Real.sqrt (12-4*Real.sqrt 3):ℂ)) ∨
    (k=I*(Real.sqrt (12+4*Real.sqrt 3):ℂ) ∨ k= -I*(Real.sqrt (12+4*Real.sqrt 3):ℂ)):=by
  rw [level_two_roots]
  have A:k^2= -12+4*(Real.sqrt 3:ℂ)↔k^2= -((12-4*Real.sqrt 3:ℝ):ℂ):=by push_cast;constructor<;>intro h<;>linear_combination h
  have B:k^2= -12-4*(Real.sqrt 3:ℂ)↔k^2= -((12+4*Real.sqrt 3:ℝ):ℂ):=by push_cast;constructor<;>intro h<;>linear_combination h
  rw [A,B,negative_square_roots k second_momentum_magnitudes.1,negative_square_roots k second_momentum_magnitudes.2]
theorem first_two_no_real_momentum (k:ℝ):
    (hMatrix 1 ((k:ℂ)^2)).det≠0 ∧ (hMatrix 2 ((k:ℂ)^2)).det≠0:=by
  constructor
  · intro E
    have A:((k:ℂ)^2)= -6:=(level_one_root _).mp E
    have H:=congrArg Complex.re A
    norm_num [pow_two,Complex.mul_re] at H
    nlinarith
  · intro E
    have A:((k:ℂ)^2)^2+24*(k:ℂ)^2+96=0:=by rwa [level_two_det] at E
    have H:=congrArg Complex.re A
    norm_num [pow_two,Complex.mul_re,Complex.mul_im] at H
    nlinarith [sq_nonneg k,sq_nonneg (k*k)]
#print axioms first_momentum_roots
#print axioms second_momentum_roots
#print axioms first_two_no_real_momentum
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

