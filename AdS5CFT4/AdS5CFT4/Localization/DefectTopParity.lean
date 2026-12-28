import AdS5CFT4.Localization.DefectTopScale
/-! # Exact reflection symmetry of the actual measured planar defect primaries
The compact sinh density is even at every positive coupling. The
orthogonal primary of every degree consequently has its true parity,
not merely the endpoint Hermite or Chebyshev parity. -/
open Real MeasureTheory Polynomial
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional
open DefectTopMoment

theorem E_neg_scale(L t:ℝ)(p:ℝ[X]):E L (-t) p=E L t p:=by
  let f:ℝ→ℝ:=fun y↦p.eval (t*y)*weight L y
  have H:=Measure.integral_comp_mul_left f (-1:ℝ)
  have A(y:ℝ):f ((-1:ℝ)*y)=p.eval (-t*y)*weight L y:=by
    unfold f weight
    rw [neg_one_mul,neg_sq]
    congr 2
    ring
  simp_rw [A] at H
  norm_num [smul_eq_mul] at H
  unfold E read
  change (∫y:ℝ,p.eval (-t*y)*weight L y)/_=(∫y:ℝ,f y)/_
  simp_rw [neg_mul]
  rw [H]

theorem rescaled_neg_power(n:ℕ):rescaled (-1) n (X^n)=X^n:=by
  unfold rescaled
  rw [pow_comp,X_comp,mul_pow,←map_pow,←mul_assoc,←map_mul,←mul_pow,
    mul_inv_cancel₀ (by norm_num:(-1:ℝ)≠0),one_pow,map_one,one_mul]

theorem read_rescaled_negative(L t:ℝ)(n:ℕ)(p:ℝ[X]):E L t (rescaled (-1) n p)=(-1)^n*E L t p:=by
  have A:E L ((-1)*t) (rescaled (-1) n p)=(-1)^n*E L t p:=by
    rw [E_apply,E_apply]
    unfold read
    simp_rw [rescaled_eval,show ∀y:ℝ,(-1:ℝ)⁻¹*((-1)*t*y)=t*y by intro y;norm_num,mul_assoc,integral_const_mul]
    ring
  rw [neg_one_mul,E_neg_scale] at A
  exact A

theorem primary_reflection{L t:ℝ}(H:0<L)(T:0<t)(n:ℕ):
    rescaled (-1) n (primary (E L t) n)=primary (E L t) n:=by
  apply unique_primary (E L t) (fun p P↦E_positive H T P) n
  · unfold rescaled
    rw [coeff_C_mul,comp_C_mul_X_coeff,primary_top,one_mul,←mul_pow,
      mul_inv_cancel₀ (by norm_num:(-1:ℝ)≠0),one_pow]
  · intro j J
    unfold rescaled
    rw [coeff_C_mul,comp_C_mul_X_coeff,primary_high _ n j J,zero_mul,mul_zero]
  · intro j
    rw [←rescaled_neg_power j.val,←rescaled_mul,read_rescaled_negative,
      primary_lower _ (fun p P↦E_positive H T P) n j,mul_zero]

theorem measure_linear_zero(L t:ℝ):E L t X=0:=by
  have Q:=read_rescaled_negative L t 1 X
  rw [←pow_one X,rescaled_neg_power] at Q
  norm_num at Q
  change read L t X=0
  linarith

theorem primary_one{L t:ℝ}(H:0<L)(T:0<t):primary (E L t) 1=X:=by
  apply Eq.symm
  apply unique_primary (E L t) (fun p P↦E_positive H T P) 1
  · simp
  · intro j J
    exact coeff_X_of_ne_one (by omega)
  · intro j
    have Z:j.val=0:=by omega
    rw [Z,pow_zero,one_mul,measure_linear_zero]

theorem diagonal_linear_zero{L t:ℝ}(H:0<L)(T:0<t)(n:ℕ):
    E L t (X*primary (E L t) n*primary (E L t) n)=0:=by
  have A:=read_rescaled_negative L t (1+n+n) (X*primary (E L t) n*primary (E L t) n)
  rw [rescaled_mul,rescaled_mul,primary_reflection H T] at A
  have X1:rescaled (-1) 1 X=X:=by simpa using rescaled_neg_power 1
  rw [X1,show 1+n+n=2*n+1 by omega,pow_succ,pow_mul,show (-1:ℝ)^2=1 by norm_num,one_pow,one_mul] at A
  linarith

#print axioms primary_reflection
#print axioms diagonal_linear_zero
end AdS5CFT4.Localization.DefectTopFunctional
