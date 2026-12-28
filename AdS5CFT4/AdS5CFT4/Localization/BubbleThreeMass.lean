import AdS5CFT4.Localization.BubbleThreeWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Original χ_y specialization, nonzero real hypermultiplet mass.
By GOP Eq.(7.48) the dimension-two moduli index contributes its
mass character divided by y. This is just the selected p=3,q=1
bubbling kernel, not the entire N=2* magnetic observable. -/
open Real
noncomputable section
namespace AdS5CFT4.Localization.BubbleThree

theorem normalized_index(r u:ℝ)(R:0<r)(U:0<u):
    (χ (-1) (r:ℂ) (u:ℂ)).re/u=
      3*(1+(u+1/u-2)/(2+r^2+1/r^2)):=by
  have E:χ (-1) (r:ℂ) (u:ℂ)=
    ((3*((1+u/r^2)/(1+1/r^2))*((1+u*r^2)/(1+r^2))):ℝ):=by
    rw [physical_index]
    unfold genusFactor
    push_cast
    simp [neg_div,mul_neg,sub_neg_eq_add,mul_div_assoc]
    ring <;>simp
  rw [E,Complex.ofReal_re]
  have H:0<1+1/r^2:=by positivity
  have I:0<1+r^2:=by positivity
  have J:0<2+r^2+1/r^2:=by positivity
  field_simp [R.ne',U.ne',H.ne',I.ne',J.ne']
  <;>ring

def physicalMass(a m:ℝ):ℝ:=
  (χ (-1) (exp (2*π*a):ℂ) (exp (2*π*m):ℂ)).re/exp (2*π*m)
lemma exp_pair(x:ℝ):exp x+1/exp x=2*cosh x:=by
  rw [cosh_eq,exp_neg,one_div];ring
lemma mass_pair(x:ℝ):
    exp (2*x)+1/exp (2*x)-2=4*sinh x^2:=by
  rw [exp_pair,cosh_two_mul,cosh_sq]
  ring
lemma scalar_pair(x:ℝ):
    2+(exp x)^2+1/(exp x)^2=4*cosh x^2:=by
  rw [show (exp x)^2=exp (2*x) by rw [two_mul,exp_add,pow_two]]
  calc
    2+exp (2*x)+1/exp (2*x)=2+(exp (2*x)+1/exp (2*x)):=by ring
    _=4*cosh x^2:=by rw [exp_pair,cosh_two_mul,sinh_sq];ring
theorem physical_formula(a m:ℝ):
    physicalMass a m=3*(1+sinh (π*m)^2/cosh (2*π*a)^2):=by
  rw [physicalMass,normalized_index _ _ (exp_pos _) (exp_pos _),
      show 2*π*m=2*(π*m) by ring,mass_pair,scalar_pair]
  field_simp [(cosh_pos _).ne']
theorem actual_derivative(a m:ℝ):
    HasDerivAt (physicalMass a) (6*π*sinh (π*m)*cosh (π*m)/cosh (2*π*a)^2) m:=by
  have E:(physicalMass a)=(fun z:ℝ↦3*(1+sinh (π*z)^2/cosh (2*π*a)^2)):=funext (physical_formula a)
  rw [E]
  have M:HasDerivAt (fun z:ℝ↦π*z) π m:=by simpa using (hasDerivAt_id m).const_mul π
  have S:=((hasDerivAt_sinh (π*m)).comp m M).pow 2
  have H:=((S.div_const (cosh (2*π*a)^2)).const_add 1).const_mul 3
  convert H using 1 <;>simp [Function.comp_def] <;>ring
theorem actual_second(a:ℝ):
    HasDerivAt (deriv (physicalMass a)) (6*π^2/cosh (2*π*a)^2) 0:=by
  have E:deriv (physicalMass a)=(fun z:ℝ↦6*π*sinh (π*z)*cosh (π*z)/cosh (2*π*a)^2):=
    funext (fun m↦(actual_derivative a m).deriv)
  rw [E]
  have M:HasDerivAt (fun z:ℝ↦π*z) π 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul π
  have S:HasDerivAt (fun z:ℝ↦sinh (π*z)) π 0:=by
    simpa [Function.comp_def] using (hasDerivAt_sinh (π*(0:ℝ))).comp 0 M
  have C:HasDerivAt (fun z:ℝ↦cosh (π*z)) 0 0:=by
    simpa [Function.comp_def] using (hasDerivAt_cosh (π*(0:ℝ))).comp 0 M
  have H:=(((S.const_mul (6*π)).mul C).div_const (cosh (2*π*a)^2))
  convert H using 1 <;>simp <;>ring
#print axioms normalized_index
#print axioms physical_formula
#print axioms actual_second
end AdS5CFT4.Localization.BubbleThree
