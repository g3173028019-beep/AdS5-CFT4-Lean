import AdS5CFT4.SUSY.ModularDegenerateTriplet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual characteristic polynomial of the selected
three-phase Hermitian marginal triplet. Its cubic
angular invariant is allowed by ST and is not fixed
by the isotropic isolated-state Hessian theorem. -/
noncomputable section
namespace AdS5CFT4.SUSY.ModularSpectrum
open Complex Matrix

def tripletPolynomial(a b c v s:ℂ):ℂ:=
  s^3-(Complex.normSq v*(Complex.normSq a+Complex.normSq b+Complex.normSq c):ℝ)*s-
    ((2*(v^3*a*b*c).re:ℝ):ℂ)

lemma pair_normRead(v a:ℂ):(v*a)*star (v*a)=(Complex.normSq v*Complex.normSq a:ℝ):=by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_mul]

lemma realPair(z:ℂ):z+star z=((2*z.re:ℝ):ℂ):=by
  apply Complex.ext <;>simp [Complex.star_def] <;>ring

theorem actual_triplet_det(a b c v s:ℂ):
    Matrix.det (s • (1:Matrix (Fin 3) (Fin 3) ℂ)-tripletMatrix a b c v)=tripletPolynomial a b c v s:=by
  rw [det_fin_three]
  norm_num [tripletMatrix,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  unfold tripletPolynomial
  have P:=pair_normRead v a
  have Q:=pair_normRead v b
  have R:=pair_normRead v c
  have T:=realPair (v^3*a*b*c)
  push_cast at P Q R
  simp only [Complex.star_def,map_mul,map_pow] at T P Q R ⊢
  push_cast at T ⊢
  linear_combination -s*(P+Q+R)-T

theorem actual_covariant_triplet_det(V:Source (Fin 3))(W:Covariant V tripletPhase (-1) rho)
    (H:∀v i j,V v i j=star (V v j i))(v s:ℂ):
    Matrix.det (s • (1:Matrix (Fin 3) (Fin 3) ℂ)-V v)=
      tripletPolynomial (V 1 1 0) (V 1 2 1) (V 1 0 2) v s:=by
  rw [actual_triplet_source V W H,actual_triplet_det]

lemma ζ_normSq:Complex.normSq ζ=1:=by exact_mod_cast (by simpa [Complex.star_def,Complex.mul_conj] using ζ_mul_star)

theorem actual_triplet_order_three(a b c v s:ℂ):
    tripletPolynomial a b c (ζ*v) s=tripletPolynomial a b c v s:=by
  have H:ζ^3=1:=by rw [pow_succ',ζ_cube]
  unfold tripletPolynomial
  rw [Complex.normSq_mul,ζ_normSq,one_mul,mul_pow,H,one_mul]

lemma actual_det_at_zero(a b c v:ℂ):
    Matrix.det (-(tripletMatrix a b c v))= -((2*(v^3*a*b*c).re:ℝ):ℂ):=by
  have H:=actual_triplet_det a b c v 0
  simpa [tripletPolynomial] using H

theorem actual_triplet_angular_nonisotropy(a b c:ℂ)(N:a*b*c≠0):
    ∃v w:ℂ,Complex.normSq v=1∧Complex.normSq w=1∧
      Matrix.det (-(tripletMatrix a b c v))≠Matrix.det (-(tripletMatrix a b c w)):=by
  by_cases K:(a*b*c).re=0
  · have L:(a*b*c).im≠0:=by
      intro J
      exact N (Complex.ext (by simpa using K) (by simpa using J))
    refine ⟨Complex.I,-Complex.I,by simp,by simp,?_⟩
    rw [actual_det_at_zero,actual_det_at_zero]
    intro H
    have E:=congrArg Complex.re H
    have Q:Complex.I^3= -Complex.I:=by rw [pow_succ',Complex.I_sq];ring
    have R:(-Complex.I)^3=Complex.I:=by rw [neg_pow,Q];norm_num
    have M:(-Complex.I*a*b*c).re=(a*b*c).im:=by
      rw [show -Complex.I*a*b*c= -Complex.I*(a*b*c) by ring]
      simp [Complex.mul_re]
    have J:(Complex.I*a*b*c).re= -(a*b*c).im:=by
      rw [show Complex.I*a*b*c=Complex.I*(a*b*c) by ring]
      simp [Complex.mul_re]
    rw [Q,R,M,J] at E
    simp only [Complex.neg_re,Complex.ofReal_re] at E
    exact L (by linarith)
  · refine ⟨1,-1,by simp,by simp,?_⟩
    rw [actual_det_at_zero,actual_det_at_zero]
    intro H
    have E:=congrArg Complex.re H
    have R:(-1:ℂ)^3=-1:=by norm_num
    rw [R] at E
    simp only [one_pow,one_mul,neg_mul,Complex.neg_re,Complex.ofReal_re] at E
    have J:(a*b*c).re=0:=by linarith
    exact K J

#print axioms actual_triplet_det
#print axioms actual_triplet_order_three
#print axioms actual_triplet_angular_nonisotropy
end AdS5CFT4.SUSY.ModularSpectrum
