import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-! Actual two-site harmonic rotation on unrestricted bosonic
Bargmann variables. The site SO(2) rotation uses the same row signs
as the established physical harmonic action. Chain rule on genuine
polynomials, not an assumed oscillator transformation. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open MvPolynomial
open scoped Classical

def w (θ : ℝ) (p q : Bool) : ℂ :=
  if p=q then Real.cos θ else if p then -(Real.sin θ:ℂ) else Real.sin θ

lemma unit_circle (θ : ℝ) : (Real.cos θ:ℂ)^2+(Real.sin θ:ℂ)^2=1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq θ

theorem row_orth (θ : ℝ) (p q : Bool) :
    w θ p false*w θ q false+w θ p true*w θ q true =
      (if p=q then 1 else 0) := by
  cases p <;> cases q <;> simp [w, ←Complex.ofReal_cos, ←Complex.ofReal_sin] <;> first | linear_combination unit_circle θ | ring

theorem col_orth (θ : ℝ) (p q : Bool) :
    w θ false p*w θ false q+w θ true p*w θ true q =
      (if p=q then 1 else 0) := by
  cases p <;> cases q <;> simp [w, ←Complex.ofReal_cos, ←Complex.ofReal_sin] <;> first | linear_combination unit_circle θ | ring

variable {I : Type*} [DecidableEq I]
abbrev B (I : Type*) := MvPolynomial (Bool×I) ℂ

def bx (θ : ℝ) (p : Bool×I) : B I :=
    C (w θ p.1 false)*X (false,p.2)+C (w θ p.1 true)*X (true,p.2)

def rotB (θ : ℝ) : B I →ₐ[ℂ] B I := aeval (bx θ)

@[simp] theorem rotB_X (θ : ℝ) (p : Bool×I) :
    rotB θ (X p) = bx θ p := aeval_X _ _

lemma deriv_bx (θ : ℝ) (s t : Bool) (i j : I) :
    pderiv (t,i) (bx θ (s,j)) =
      if i=j then C (w θ s t) else 0 := by
  cases t <;> by_cases h:i=j <;> simp [bx,pderiv_mul,pderiv_X,h]

theorem actual_boson_chain (θ : ℝ) (t : Bool) (i : I) (p : B I) :
    pderiv (t,i) (rotB θ p) =
      C (w θ false t)*rotB θ (pderiv (false,i) p)+
      C (w θ true t)*rotB θ (pderiv (true,i) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rotB]
  | add p q hp hq =>
    simp only [map_add,hp,hq,mul_add]; ring
  | mul_X p a hp =>
    obtain ⟨s,j⟩ := a
    simp only [map_mul,pderiv_mul,rotB_X,hp,deriv_bx,pderiv_X,Pi.single_apply]
    cases s <;> by_cases h:i=j <;> simp [h,eq_comm] <;> ring

#print axioms row_orth
#print axioms col_orth
#print axioms actual_boson_chain
end AdS5CFT4.SUSY.HarmonicPair
