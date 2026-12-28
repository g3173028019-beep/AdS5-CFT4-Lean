import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Small-spin planar SL₂ resolvent with regularity at both Zhukovsky endpoints. See arXiv:1205.0018v2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Basso
open Complex Filter Set
open scoped Topology
set_option linter.unusedSimpArgs false

def original (j Γ S L c d p m x:ℂ):=(j+Γ+2)*c/x+(L/2)*(c+d*x)/x^2-p/(x-1)-m/(x+1)
def linearSource (S L c p m x:ℂ):=L*c/(2*x^2)+(2*p+2*m-L*S)/(2*x)-p/(x-1)-m/(x+1)
def alternateExpression (S L c p m x:ℂ):=c/(2*x^2)+(2*p+2*m-L*S)/(2*x)-p/(x-1)-m/(x+1)

theorem eliminate_far (j Γ S L c d p m:ℂ) (D:L*d=2*p+2*m-2*(j+Γ+2)*c-L*S) {x:ℂ} (X:x≠0):
    original j Γ S L c d p m x=linearSource S L c p m x ∧
    linearSource S L c p m x-alternateExpression S L c p m x=(L-1)*c/(2*x^2):=by
  unfold original linearSource alternateExpression
  constructor
  · suffices (j+Γ+2)*c/x+L/2*((c+d*x)/x^2)=L*c/(2*x^2)+(2*p+2*m-L*S)/(2*x) by linear_combination this
    field_simp [X];linear_combination x*D
  · ring

def kinetic (x:ℂ):=x^2*(x^2-1)
def drift (j L x:ℂ):=(j+2)*x*(x^2-1)-2*x^3-L/2*(x^2-1)^2
def forcing (S L c p m x:ℂ):=L*c/2*(x^2-1)+(2*p+2*m-L*S)/2*x*(x^2-1)-p*x^2*(x+1)-m*x^2*(x-1)
def k1 (x:ℂ):=4*x^3-2*x
def d1 (j L x:ℂ):=(j+2)*(3*x^2-1)-6*x^2-2*L*x*(x^2-1)
def f1 (S L c p m x:ℂ):=L*c*x+(2*p+2*m-L*S)/2*(3*x^2-1)-p*(3*x^2+2*x)-m*(3*x^2-2*x)
theorem polynomial_jets (j S L c p m x:ℂ):
    HasDerivAt kinetic (k1 x) x ∧ HasDerivAt (drift j L) (d1 j L x) x ∧
    HasDerivAt (forcing S L c p m) (f1 S L c p m x) x:=by
  have I:=hasDerivAt_id x;have P:=hasDerivAt_pow 2 x;have Q:=hasDerivAt_pow 3 x
  have M:=P.sub_const 1
  have V:HasDerivAt (fun z:ℂ=>z*(z^2-1)) (3*x^2-1) x:=by
    apply (I.fun_mul M).congr_deriv;simp;ring
  refine ⟨?_,?_,?_⟩
  · apply (P.fun_mul M).congr_deriv;simp [k1];ring
  · apply ((((I.const_mul (j+2)).fun_mul M).fun_sub (Q.const_mul 2)).fun_sub ((M.pow 2).const_mul (L/2))).congr_deriv
    simp [d1];ring
  · have Z:=((M.const_mul (L*c/2)).fun_add ((I.const_mul ((2*p+2*m-L*S)/2)).fun_mul M)).fun_sub
        ((P.const_mul p).fun_mul (I.add_const 1))
    apply (Z.fun_sub ((P.const_mul m).fun_mul (I.sub_const 1))).congr_deriv;simp [f1];ring

def regularAt (j S L c p m:ℂ) (G:ℂ→ℂ) (x:ℂ):=
  ContDiffAt ℂ 2 G x ∧ ∀ᶠ y in 𝓝 x,kinetic y*deriv G y+drift j L y*G y=forcing S L c p m y

theorem differentiated {j S L c p m x:ℂ} {G:ℂ→ℂ} (R:regularAt j S L c p m G x):
    k1 x*deriv G x+kinetic x*deriv (deriv G) x+d1 j L x*G x+drift j L x*deriv G x=f1 S L c p m x:=by
  obtain ⟨K,D,F⟩:=polynomial_jets j S L c p m x
  have U:ContDiffAt ℂ 1 (deriv G) x:=R.1.derivWithin (by decide)
  have V:HasDerivAt (fun y=>kinetic y*deriv G y+drift j L y*G y)
      (k1 x*deriv G x+kinetic x*deriv (deriv G) x+(d1 j L x*G x+drift j L x*deriv G x)) x:=
    (K.fun_mul (U.differentiableAt (by norm_num)).hasDerivAt).fun_add
      (D.fun_mul (R.1.differentiableAt (by norm_num)).hasDerivAt)
  have E:(fun y=>kinetic y*deriv G y+drift j L y*G y)=ᶠ[𝓝 x] forcing S L c p m:=R.2
  have eq:=E.deriv_eq;rw [V.deriv,F.deriv] at eq;linear_combination eq

theorem eliminate_endpoints {j S L:ℂ} (G:ℂ→ℂ)
    (P:regularAt j S L (G 0) (G 1) (G (-1)) G 1) (M:regularAt j S L (G 0) (G 1) (G (-1)) G (-1)):
    let Γ:=G (-1)-G 1
    L*G 0= -(j+1)*Γ ∧ 2*j*G 1= -j*Γ-L*S ∧ 2*j*G (-1)=j*Γ-L*S:=by
  have A:=differentiated P;have B:=differentiated M
  simp only [k1,d1,f1,kinetic,drift] at A B;dsimp only
  constructor
  · linear_combination (-1/2:ℂ)*A+(1/2:ℂ)*B
  constructor
  · linear_combination (1/2:ℂ)*A+(1/2:ℂ)*B
  · linear_combination (1/2:ℂ)*A+(1/2:ℂ)*B

end AdS5CFT4.Perturbative.Basso
#print axioms AdS5CFT4.Perturbative.Basso.eliminate_far
#print axioms AdS5CFT4.Perturbative.Basso.eliminate_endpoints
