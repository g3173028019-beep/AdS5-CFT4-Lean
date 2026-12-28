import AdS5CFT4.Localization.MassLocalExpectation
import AdS5CFT4.Localization.MatrixStein
/-! # All finite-color Cartan polynomials admit the genuine mass jets
An arbitrary multi-trace or a finite linear combination after removing
sphere curvature mixing is a literal Cartan polynomial. Polynomial
growth is dominated by a real exponential in Σ|x_i|; this neither
assumes an independent Cartan law nor a finite generating function
for positive real exponentials of high-degree operators.
-/
noncomputable section
open Real MeasureTheory Finset Filter Set MvPolynomial
namespace AdS5CFT4.Localization.MassLocal
open MassLinear

abbrev Poly(N:ℕ):=MvPolynomial (Fin N) ℝ

theorem eval_measurable{N:ℕ}(p:Poly N):Measurable (fun x:cartan N↦eval x p):=by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q P Q => simpa only [map_add,Pi.add_apply] using P.fun_add Q
  | mul_X p i P => simpa only [map_mul,eval_X,Pi.mul_apply] using P.fun_mul (measurable_pi_apply i)

theorem exp_bound{N:ℕ}(p:Poly N):∃c b:ℝ,0≤c ∧ 0≤b ∧
    ∀x:cartan N,|eval x p|≤c*exp (b*size x):=by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨|a|,0,abs_nonneg _,le_rfl,by simp⟩
  | add p q P Q =>
    obtain ⟨c,b,C,B,H⟩:=P
    obtain ⟨d,e,D,E,J⟩:=Q
    refine ⟨c+d,b+e,by positivity,by positivity,?_⟩
    intro x
    simp only [map_add]
    calc
      _≤|eval x p|+|eval x q|:=abs_add_le _ _
      _≤c*exp (b*size x)+d*exp (e*size x):=add_le_add (H x) (J x)
      _≤(c+d)*exp ((b+e)*size x):=by
        rw [add_mul]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (size_nonneg x))) C
        · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (size_nonneg x))) D
  | mul_X p i P =>
    obtain ⟨c,b,C,B,H⟩:=P
    refine ⟨c,b+1,C,by positivity,?_⟩
    intro x
    have E:|x i|≤exp (size x):=(coord_le x i).trans (by linarith [add_one_le_exp (size x)])
    simp only [map_mul,eval_X,abs_mul]
    calc
      _≤(c*exp (b*size x))*exp (size x):=mul_le_mul (H x) E (abs_nonneg _) (by positivity)
      _=_:=by rw [add_mul,one_mul,exp_add];ring

def polynomial{N:ℕ}(p:Poly N):Signed N where
  f:=fun x↦eval x p
  meas:=eval_measurable p
  cap:=(exp_bound p).choose
  slope:=(exp_bound p).choose_spec.choose
  cap0:=(exp_bound p).choose_spec.choose_spec.1
  slope0:=(exp_bound p).choose_spec.choose_spec.2.1
  bound:=(exp_bound p).choose_spec.choose_spec.2.2

def localMoment{N:ℕ}(p:Poly N)(s m:ℝ):ℝ:=expect (polynomial p) s m
def measuredMoment{N:ℕ}(p:Poly N):ℝ:=expectation0 (polynomial p)
def localCurvature{N:ℕ}(p:Poly N)(s:ℝ):ℝ:=curvatureCov (polynomial p) s

@[simp] theorem localMoment_zero{N:ℕ}(p:Poly N)(s:ℝ):localMoment p s 0=measuredMoment p:=expect0 _ _
theorem polynomial_mass_jets{N:ℕ}(p:Poly N)(s:ℝ):
    HasDerivAt (localMoment p s) 0 0 ∧ HasDerivAt (deriv (localMoment p s)) (localCurvature p s) 0 :=
  ⟨no_linear_mass _ _,actual_second_derivative _ _⟩

#print axioms polynomial_mass_jets
end AdS5CFT4.Localization.MassLocal
