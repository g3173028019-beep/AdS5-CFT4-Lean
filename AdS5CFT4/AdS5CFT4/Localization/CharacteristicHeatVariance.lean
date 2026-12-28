import AdS5CFT4.Localization.CharacteristicHeat
/-! Actual measured Gaussian convolution takes a scaled Hermite
polynomial of variance v to that of variance v−σ². The derivative
moves through the finite polynomial transform, not a guessed
asymptotic derivative. Useful for the single SU determinant readout. -/
open Polynomial Module MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.CharacteristicHeat
@[simp] lemma scaled_zero(δ:ℝ):scaledHermite δ 0=1:=by simp [scaledHermite]
lemma scaled_lower{δ:ℝ}(D:δ≠0)(n:ℕ):
    (scaledHermite δ (n+1)).derivative=C (n+1:ℝ)*scaledHermite δ n:=by
  unfold scaledHermite
  rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_comp,hermiteR_lower,mul_comp,C_comp,
    derivative_mul,derivative_C,zero_mul,zero_add,derivative_X,mul_one]
  have E:C (δ^(n+1))*C δ⁻¹=C (δ^n):=by rw [←map_mul,pow_succ,mul_assoc,mul_inv_cancel₀ D,mul_one]
  rw [show C (δ^(n+1))*(C δ⁻¹*(C (↑(n+1):ℝ)*(hermiteR n).comp (C δ⁻¹*X)))=
      (C (δ^(n+1))*C δ⁻¹)*(C (↑(n+1):ℝ)*(hermiteR n).comp (C δ⁻¹*X)) by ring,E,Nat.cast_succ]
  ring
lemma scaled_raise{δ:ℝ}(D:δ≠0)(n:ℕ):
    scaledHermite δ (n+1)=X*scaledHermite δ n-C (δ^2)*(scaledHermite δ n).derivative:=by
  unfold scaledHermite
  rw [hermiteR_raise,sub_comp,mul_comp,X_comp,derivative_mul,derivative_C,zero_mul,zero_add,derivative_comp,
    derivative_mul,derivative_C,zero_mul,zero_add,derivative_X,mul_one,mul_sub]
  have E₁:C (δ^(n+1))*C δ⁻¹=C (δ^n):=by rw [←map_mul,pow_succ,mul_assoc,mul_inv_cancel₀ D,mul_one]
  have E₂:C (δ^2)*C (δ^n)*C δ⁻¹=C (δ^(n+1)):=by
    rw [←map_mul,←map_mul]
    congr 1
    rw [pow_succ]
    field_simp
    rw [pow_succ']
  rw [show C (δ^(n+1))*(C δ⁻¹*X*(hermiteR n).comp (C δ⁻¹*X))=
      X*(C (δ^(n+1))*C δ⁻¹)*(hermiteR n).comp (C δ⁻¹*X) by ring,E₁]
  rw [show C (δ^2)*(C (δ^n)*(C δ⁻¹*(hermiteR n).derivative.comp (C δ⁻¹*X)))=
      (C (δ^2)*C (δ^n)*C δ⁻¹)*(hermiteR n).derivative.comp (C δ⁻¹*X) by ring,E₂]
  ring
lemma source_poly_read(σ h:ℝ)(p:ℝ[X]):atSource σ h p=gaussianPoly (p.comp (translated σ h)) 0:=rfl
lemma source_stein(σ h:ℝ)(p:ℝ[X]):
    atSource σ h (X*p)=h*atSource σ h p+σ^2*atSource σ h p.derivative:=by
  let q:=translated σ h
  simp only [source_poly_read]
  have J:q*p.comp q=C h*(p.comp q)+C σ*(X*p.comp q):=by
    calc
      _=(C h+C σ*X)*(p.comp q):=rfl
      _=_:=by ring
  rw [mul_comp,X_comp,show translated σ h*(p.comp (translated σ h))=C h*(p.comp (translated σ h))+C σ*(X*p.comp (translated σ h)) from J,gaussianPoly_add,gaussianPoly_C_mul,gaussianPoly_C_mul,gaussianPoly_stein]
  rw [zero_mul,zero_add]
  have E:q.derivative=C σ:=by simp [q,translated,derivative_mul]
  rw [derivative_comp,show (translated σ h).derivative=C σ from E,gaussianPoly_C_mul]
  ring
lemma heat_mulX(σ:ℝ)(S:σ≠0)(p:ℝ[X]):
    heat σ S (X*p)=X*heat σ S p+C (σ^2)*heat σ S p.derivative:=by
  apply Polynomial.funext
  intro h
  rw [heat_eval_actual,eval_add,eval_mul,eval_mul,eval_X,eval_C,heat_eval_actual,heat_eval_actual,
    ←source_actual,←source_actual,←source_actual,source_stein]
lemma heat_derivative(σ:ℝ)(S:σ≠0)(p:ℝ[X]):
    heat σ S p.derivative=(heat σ S p).derivative:=by
  let f:ℝ[X] →ₗ[ℝ] ℝ[X]:=(heat σ S).toLinearMap.comp derivative
  let g:ℝ[X] →ₗ[ℝ] ℝ[X]:=derivative.comp (heat σ S).toLinearMap
  have E:f=g:=by
    apply (scaledBasis σ S).ext
    intro n
    rw [basis_read σ S n]
    change heat σ S (scaledHermite σ n).derivative=(heat σ S (scaledHermite σ n)).derivative
    rw [heat_basis σ S]
    cases n with
    | zero=>simp
    | succ n=>
      rw [scaled_lower S,←smul_eq_C_mul,map_smul,heat_basis σ S,smul_eq_C_mul,derivative_X_pow_succ]
  exact congrArg (fun f:ℝ[X] →ₗ[ℝ] ℝ[X]↦f p) E
theorem heat_variance(σ δ:ℝ)(S:σ≠0)(D:δ≠0)(V:δ^2=1+σ^2)(n:ℕ):
    heat σ S (scaledHermite δ n)=hermiteR n:=by
  induction n with
  | zero=>simpa using heat_basis σ S 0
  | succ n IH=>
    rw [scaled_raise D,map_sub,heat_mulX]
    rw [←smul_eq_C_mul (p:=(scaledHermite δ n).derivative) (δ^2),map_smul]
    rw [heat_derivative,IH,hermiteR_raise,V,smul_eq_C_mul,map_add,map_one]
    ring
#print axioms heat_variance
end AdS5CFT4.Localization.CharacteristicHeat
