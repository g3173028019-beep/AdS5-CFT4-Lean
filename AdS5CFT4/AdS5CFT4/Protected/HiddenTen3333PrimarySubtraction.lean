import AdS5CFT4.Protected.HiddenTen3333FirstJet
import AdS5CFT4.Protected.HiddenTen3333SecondShell
/-! Exact degree-five antisymmetrized position jet. The first
same-charge log starts at twist six, and the two possible
degree-five long singlet primaries are twist-six spin two and
twist-eight spin zero. The normalized Gauss block descendant
of the actual twist-six spin-zero primary is subtracted before
identifying either coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeRow
open Polynomial AdS5CFT4.SUSY.PositiveBlock

def secondCoef:ℝ:=unitSecond.re
def rawJet(x y:ℝ):ℝ[X]:=
 let xx:=C x*X
 let yy:=C y*X
 let z:=xx+yy-xx*yy
 (xx-yy)*(xx*yy*(C (firstCoef 0)+C (firstCoef 1)*z+C (firstCoef 2)*z^2)+
     (xx*yy)^2*C secondCoef)

lemma raw_expansion(x y:ℝ):rawJet x y=
   C ((x-y)*x*y*firstCoef 0)*X^3+
   C ((x-y)*x*y*firstCoef 1*(x+y))*X^4+
   C ((x-y)*x*y*(-firstCoef 1*x*y+firstCoef 2*(x+y)^2+secondCoef*x*y))*X^5+
   C ((x-y)*x*y*(-2*firstCoef 2*(x+y)*x*y))*X^6+
   C ((x-y)*x*y*firstCoef 2*(x*y)^2)*X^7:=by
    apply Polynomial.funext
    intro e
    simp [rawJet]
    ring

theorem actual_degree_five(x y:ℝ):(rawJet x y).coeff 5=
 (x-y)*x*y*(-firstCoef 1*x*y+firstCoef 2*(x+y)^2+secondCoef*x*y):=by
 rw [raw_expansion]
 norm_num only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
 <;>simp

theorem actual_degree_three(x y:ℝ):(rawJet x y).coeff 3=
 firstCoef 0*(x^2*y-x*y^2):=by
 rw [raw_expansion]
 norm_num only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
 <;>simp <;>ring

/-- The degree ≤ 2 jet of the actual analytic normalized chiral
Gauss factors is enough because the primary itself has total
degree three. Higher analytic coefficients have degree ≥3. -/
def gaussJet(h x:ℝ):ℝ[X]:=C (coeff h 0)+C (coeff h 1*x)*X+C (coeff h 2*x^2)*X^2
def ancestor(x y:ℝ):ℝ[X]:=C (firstCoef 0)*(C (x^2*y)*X^3*gaussJet 5 x*gaussJet 4 y-
   C (x*y^2)*X^3*gaussJet 4 x*gaussJet 5 y)

lemma gauss_values:
 coeff 5 0=1 ∧ coeff 4 0=1 ∧ coeff 5 1=5/2∧ coeff 4 1=2∧
 coeff 5 2=45/11 ∧ coeff 4 2=25/9:=by
 norm_num [coeff,step]

theorem actual_ancestor_five(x y:ℝ):(ancestor x y).coeff 5=
 firstCoef 0*((45/11)*(x^4*y-x*y^4)+(20/9)*(x^3*y^2-x^2*y^3)):=by
 unfold ancestor gaussJet
 obtain ⟨A,B,C0,D,E,F⟩:=gauss_values
 rw [A,B,C0,D,E,F]
 have H:
   C (firstCoef 0)*(C (x^2*y)*X^3*(C 1+C (5/2*x)*X+C (45/11*x^2)*X^2)*
      (C 1+C (2*y)*X+C (25/9*y^2)*X^2)-
    C (x*y^2)*X^3*(C 1+C (2*x)*X+C (25/9*x^2)*X^2)*
      (C 1+C (5/2*y)*X+C (45/11*y^2)*X^2))=
    C (firstCoef 0*(x^2*y-x*y^2))*X^3+
    C (firstCoef 0*(5/2)*(x^3*y-x*y^3))*X^4+
    C (firstCoef 0*((45/11)*(x^4*y-x*y^4)+(20/9)*(x^3*y^2-x^2*y^3)))*X^5+
    C (firstCoef 0*( (90/11)*(x^4*y^2-x^2*y^4)))*X^6+
    C (firstCoef 0*(45/11)*(25/9)*(x^4*y^3-x^3*y^4))*X^7:=by
      apply Polynomial.funext
      intro e
      simp;ring
 rw [H]
 norm_num only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
 <;>simp

theorem true_subtracted_primary_jet(x y:ℝ):
 (rawJet x y-ancestor x y).coeff 5=
 (-3/28:ℝ)*(x^4*y-x*y^4)+(-47/42:ℝ)*(x^3*y^2-x^2*y^3):=by
 rw [Polynomial.coeff_sub,actual_degree_five,actual_ancestor_five,
  first_three_coefficients.1,first_three_coefficients.2.1,first_three_coefficients.2.2]
 unfold secondCoef;rw [unit_second_raw]
 norm_num [Complex.div_re,Complex.neg_re,Complex.normSq_apply]
 ring

/-- Distinct leading monomials of the two actual even-spin
families are independent. The selected 3333 twist-eight primary
coefficient is not the raw V=1 second-shell coefficient. -/
theorem unique_primary_two(a b:ℝ)
 (H:∀x y:ℝ,(rawJet x y-ancestor x y).coeff 5=
       a*(x^4*y-x*y^4)+b*(x^3*y^2-x^2*y^3)):
 a= -3/28 ∧ b= -47/42:=by
 have E:=H 2 1
 have F:=H 3 1
 rw [true_subtracted_primary_jet] at E F
 norm_num at E F
 constructor <;>linarith

#print axioms actual_degree_three
#print axioms true_subtracted_primary_jet
#print axioms unique_primary_two
end AdS5CFT4.Protected.HiddenTen.ThreeRow
