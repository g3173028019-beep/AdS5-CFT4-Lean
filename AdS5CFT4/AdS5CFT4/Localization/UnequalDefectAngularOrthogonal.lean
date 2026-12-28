import AdS5CFT4.Localization.UnequalDefectAngularKernel
import Mathlib.Algebra.Polynomial.Degree.Lemmas
/-! The genuine real S² polar measure has an orthogonal polynomial
projector, not an assumed Fourier-mode label. The physical angular
block is normalized by its highest w^s coefficient, equivalent to
its highest x^s coefficient being 4^s for x=(w+2+w⁻¹)/4. -/
noncomputable section
open Polynomial Real MeasureTheory Set
namespace AdS5CFT4.Localization.UnequalDefect

def angPoly(s:ℕ):ℝ[X]:=C ((-1:ℝ)^s/(s.factorial:ℝ))*derivative^[s] (qPoly s)

lemma angPoly_eval(s:ℕ)(x:ℝ):(angPoly s).eval x=angP s x:=by
  simp [angPoly,angP,qDiff]

lemma q_degree(s:ℕ):(qPoly s).natDegree=2*s:=by
  have V:(1-X:ℝ[X])=-(X-C 1):=by simp
  have A:(1-X:ℝ[X]).natDegree=1:=by rw [V,natDegree_neg,natDegree_X_sub_C]
  have B:(1-X:ℝ[X])≠0:=by rw [V,neg_ne_zero];exact X_sub_C_ne_zero 1
  unfold qPoly
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ B),natDegree_pow,natDegree_pow,
      natDegree_X,A]
  omega

lemma q_top(s:ℕ):(qPoly s).coeff (2*s)=(-1:ℝ)^s:=by
  rw [←q_degree,←Polynomial.leadingCoeff]
  have V:(1-X:ℝ[X])=-(X-C 1):=by simp
  unfold qPoly
  rw [leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,leadingCoeff_X,one_pow,V]
  rw [leadingCoeff_neg,leadingCoeff_X_sub_C,one_mul]

lemma ang_degree(s:ℕ):(angPoly s).natDegree≤s:=by
  unfold angPoly
  apply (natDegree_C_mul_le _ _).trans
  exact (natDegree_iterate_derivative _ s).trans (by rw [q_degree];omega)

lemma ang_top(s:ℕ):(angPoly s).coeff s=((2*s).choose s:ℝ):=by
  unfold angPoly
  rw [coeff_C_mul,coeff_iterate_derivative,show s+s=2*s by omega,q_top,Nat.descFactorial_eq_factorial_mul_choose]
  simp only [nsmul_eq_mul,Nat.cast_mul]
  have Z:(s.factorial:ℝ)≠0:=by positivity
  have H:((-1:ℝ)^s)^2=1:=by rw [←pow_mul,show s*2=2*s by omega,pow_mul];norm_num
  calc _=((-1:ℝ)^s)^2*((2*s).choose s:ℝ):=by field_simp [Z] <;> ring
    _=_:=by rw [H,one_mul]

lemma poly_jets(P:ℝ[X])(k:ℕ)(x:ℝ):
    HasDerivAt (fun y ↦ (derivative^[k] P).eval y) ((derivative^[k+1] P).eval x) x:=by
  rw [Function.iterate_succ_apply']
  exact (derivative^[k] P).hasDerivAt x

lemma top_derivative (P:ℝ[X]) (s:ℕ) (H:P.natDegree≤s):
    derivative^[s] P=C ((s.factorial:ℝ)*P.coeff s):=by
  ext k
  rw [coeff_iterate_derivative,coeff_C]
  by_cases Z:k=0
  · subst k;simp [nsmul_eq_mul,Nat.descFactorial_self]
  · rw [if_neg Z,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<k+s)]
    simp

theorem polynomial_measure (P:ℝ[X]) (s:ℕ)(H:P.natDegree≤s):
    (∫x in (0:ℝ)..1,angP s x*P.eval x)=P.coeff s*angularMass s:=by
  let u:ℕ→ℝ→ℝ:=fun j x ↦(derivative^[j] P).eval x
  have T:=measured_transfer s u
    (fun j=> (Polynomial.continuous (derivative^[j] P)).continuousOn)
    (fun j x _=>poly_jets P j x)
  have E: u 0=P.eval:=by funext x;simp [u]
  have F: u s=fun _ ↦(s.factorial:ℝ)*P.coeff s:=by
    funext x;unfold u;rw [top_derivative P s H,eval_C]
  rw [E,F] at T
  rw [intervalIntegral.integral_const_mul,←angularMass] at T
  field_simp [show (s.factorial:ℝ)≠0 by positivity] at T
  exact T

theorem measured_angular_orthogonal {s t:ℕ}(H:s≠t):
    (∫x in (0:ℝ)..1,angP s x*angP t x)=0:=by
  rcases lt_or_gt_of_ne H with A|A
  · simp_rw [mul_comm (angP s _),←angPoly_eval s]
    rw [polynomial_measure _ _ ((ang_degree s).trans A.le),
      coeff_eq_zero_of_natDegree_lt ((ang_degree s).trans_lt A),zero_mul]
  · simp_rw [←angPoly_eval t]
    rw [polynomial_measure _ _ ((ang_degree t).trans A.le),
      coeff_eq_zero_of_natDegree_lt ((ang_degree t).trans_lt A),zero_mul]

def normalizedAngle(s:ℕ)(x:ℝ):ℝ:=(4:ℝ)^s/((2*s).choose s:ℝ)*angP s x
def spinProject(s:ℕ)(f:ℝ→ℝ):ℝ:=
  (∫x in (0:ℝ)..1,angP s x*f x)/((4:ℝ)^s*angularMass s)

theorem spin_project_orthonormal(s t:ℕ):spinProject s (normalizedAngle t)=(if s=t then 1 else 0):=by
  unfold spinProject normalizedAngle
  simp_rw [show ∀x:ℝ,angP s x*((4:ℝ)^t/((2*t).choose t:ℝ)*angP t x)=
    ((4:ℝ)^t/((2*t).choose t:ℝ))*(angP s x*angP t x) by intro x;ring]
  rw [intervalIntegral.integral_const_mul]
  by_cases H:s=t
  · subst t;rw [if_pos rfl]
    simp_rw [←angPoly_eval s]
    rw [show (∫x in (0:ℝ)..1,(angPoly s).eval x*(angPoly s).eval x)=
        (∫x in (0:ℝ)..1,angP s x*(angPoly s).eval x) by simp_rw [angPoly_eval]]
    rw [polynomial_measure _ _ (ang_degree s),ang_top]
    have Z:((2*s).choose s:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (show s≤2*s by omega)).ne'
    have M:angularMass s≠0:=(angularMass_pos s).ne'
    field_simp [Z,M]
  · rw [if_neg H,measured_angular_orthogonal H,mul_zero,zero_div]

#print axioms polynomial_measure
#print axioms spin_project_orthonormal
end AdS5CFT4.Localization.UnequalDefect
