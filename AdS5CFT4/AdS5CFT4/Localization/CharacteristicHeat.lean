import AdS5CFT4.Localization.Hermite
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Basis
/-! Exact polynomial Gaussian convolution and inverse via the actual
Hermite basis. The inverse is algebraic on all finite polynomials; no
approximate backwards heat PDE or convergent infinite series is used.
This is the true center-factor inversion needed for finite-rank SU
multi-determinant insertions. -/
open Polynomial MeasureTheory Module
noncomputable section
namespace AdS5CFT4.Localization.CharacteristicHeat
def shiftedHermite (n:ℕ)(h:ℝ):ℝ[X]:=(hermiteR n).comp (X+C h)
lemma shifted_recur (n:ℕ)(h:ℝ):
    shiftedHermite (n+1) h=X*shiftedHermite n h+C h*shiftedHermite n h-(shiftedHermite n h).derivative:=by
  unfold shiftedHermite
  rw [hermiteR_raise,sub_comp,mul_comp,X_comp,derivative_comp]
  simp only [derivative_add,derivative_X,derivative_C,add_zero,one_mul,add_mul]
lemma shifted_average (n:ℕ)(h:ℝ):gaussianPoly (shiftedHermite n h) 0=h^n:=by
  induction n with
  | zero=>simp [shiftedHermite,gaussianPoly]
  | succ n IH=>
    rw [shifted_recur,gaussianPoly_sub,gaussianPoly_add,gaussianPoly_stein,gaussianPoly_C_mul,IH,pow_succ]
    ring
def translated (σ h:ℝ):ℝ[X]:=C h+C σ*X
def atSource (σ h:ℝ):(ℝ[X]) →ₗ[ℝ] ℝ where
  toFun p:=gaussianPoly (p.comp (translated σ h)) 0
  map_add' p q:=by rw [add_comp,gaussianPoly_add]
  map_smul' a p:=by
    change gaussianPoly ((a • p).comp (translated σ h)) 0=a*gaussianPoly (p.comp (translated σ h)) 0
    rw [smul_eq_C_mul,mul_comp,C_comp,gaussianPoly_C_mul]
lemma source_integrable (p:ℝ[X])(σ h:ℝ):
    Integrable (fun z:ℝ↦p.eval (h+σ*z)) stdGaussian:=by
  simpa [translated,eval_comp] using integrable_gaussianPoly (p.comp (translated σ h)) 0
lemma source_actual (p:ℝ[X])(σ h:ℝ):
    atSource σ h p=∫z:ℝ,p.eval (h+σ*z) ∂stdGaussian:=by
  simp [atSource,gaussianPoly,translated,eval_comp]
def scaledHermite (σ:ℝ)(n:ℕ):ℝ[X]:=C (σ^n)*(hermiteR n).comp (C σ⁻¹*X)
lemma scaled_eval (σ z:ℝ)(n:ℕ):
    (scaledHermite σ n).eval z=σ^n*(hermiteR n).eval (σ⁻¹*z):=by
  simp [scaledHermite,eval_comp]
lemma scaled_monic {σ:ℝ}(S:σ≠0)(n:ℕ):(scaledHermite σ n).Monic:=by
  unfold scaledHermite Monic
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp]
  · rw [(hermiteR_monic n).leadingCoeff,hermiteR_natDegree,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one,one_mul,←mul_pow,mul_inv_cancel₀ S,one_pow]
  · rw [natDegree_C_mul_X _ (inv_ne_zero S)]
    norm_num
lemma scaled_degree {σ:ℝ}(S:σ≠0)(n:ℕ):(scaledHermite σ n).degree=n:=by
  rw [degree_eq_natDegree (scaled_monic S n).ne_zero]
  norm_cast
  unfold scaledHermite
  rw [natDegree_C_mul (pow_ne_zero _ S),natDegree_comp,hermiteR_natDegree,natDegree_C_mul_X _ (inv_ne_zero S),mul_one]
def seq (σ:ℝ)(S:σ≠0):Polynomial.Sequence ℝ where
  elems' := scaledHermite σ
  degree_eq' := scaled_degree S
def scaledBasis (σ:ℝ)(S:σ≠0):Basis ℕ ℝ ℝ[X]:=
  (seq σ S).basis (fun n↦by change IsUnit (scaledHermite σ n).leadingCoeff;rw [(scaled_monic S n).leadingCoeff];exact isUnit_one)
lemma basis_read(σ:ℝ)(S:σ≠0)(n:ℕ):scaledBasis σ S n=scaledHermite σ n:=
  (seq σ S).basis_eq_self _ _
def heat (σ:ℝ)(S:σ≠0):ℝ[X]≃ₗ[ℝ]ℝ[X]:=
  (scaledBasis σ S).equiv (Polynomial.basisMonomials ℝ) (Equiv.refl ℕ)
lemma heat_basis (σ:ℝ)(S:σ≠0)(n:ℕ):heat σ S (scaledHermite σ n)=X^n:=by
  rw [←basis_read σ S n,heat,Module.Basis.equiv_apply]
  simp [Polynomial.coe_basisMonomials,monomial_one_right_eq_X_pow]
theorem real_heat_basis (σ:ℝ)(S:σ≠0)(h:ℝ)(n:ℕ):atSource σ h (scaledHermite σ n)=h^n:=by
  rw [source_actual]
  simp_rw [scaled_eval]
  have E(z:ℝ):σ⁻¹*(h+σ*z)=z+h/σ:=by field_simp;ring
  simp_rw [E,integral_const_mul]
  have B:(∫z:ℝ,(hermiteR n).eval (z+h/σ) ∂stdGaussian)=(h/σ)^n:=by
    simpa [shiftedHermite,gaussianPoly,eval_comp] using shifted_average n (h/σ)
  rw [B,←mul_pow]
  congr 1
  field_simp
theorem heat_eval_actual (σ:ℝ)(S:σ≠0)(h:ℝ)(p:ℝ[X]):
    (heat σ S p).eval h=∫z:ℝ,p.eval (h+σ*z) ∂stdGaussian:=by
  let f:(ℝ[X]) →ₗ[ℝ] ℝ:=(Polynomial.leval h).comp (heat σ S).toLinearMap
  have F:f=atSource σ h:=by
    apply (scaledBasis σ S).ext
    intro n
    rw [basis_read σ S n]
    change (heat σ S (scaledHermite σ n)).eval h=atSource σ h (scaledHermite σ n)
    rw [heat_basis σ S n,real_heat_basis σ S h n,eval_pow,eval_X]
  exact (congrArg (fun f:(ℝ[X]) →ₗ[ℝ] ℝ↦f p) F).trans (source_actual p σ h)
theorem inverse_basis(σ:ℝ)(S:σ≠0)(n:ℕ):
    (heat σ S).symm (X^n)=scaledHermite σ n:=by
  apply (heat σ S).injective
  rw [LinearEquiv.apply_symm_apply,heat_basis]
#print axioms heat_eval_actual
#print axioms inverse_basis
end AdS5CFT4.Localization.CharacteristicHeat
