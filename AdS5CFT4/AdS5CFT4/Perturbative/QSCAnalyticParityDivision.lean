import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! True analytic removal of odd/even residual powers near
the infinite-rapidity coordinate w=0. This is used to
construct the actual finite asymptotic QSC approximants,
not an assumed formal coefficient cancellation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Transfer
open Complex Filter
open scoped Topology

theorem odd_zero(f:ℂ→ℂ)(O:Function.Odd f):f 0=0:=by
  have E:=O 0
  rw [neg_zero] at E
  linear_combination E/2

theorem even_deriv_zero(f:ℂ→ℂ)(A:AnalyticAt ℂ f 0)(E:Function.Even f):deriv f 0=0:=by
  have H:HasDerivAt f (deriv f 0) 0:=A.differentiableAt.hasDerivAt
  have N:HasDerivAt (fun z:ℂ=> -z) (-1) 0:=by
    simpa only [zero_sub] using HasDerivAt.const_sub (0:ℂ) (hasDerivAt_id' (x:=(0:ℂ)))
  have J:HasDerivAt (fun z:ℂ=>f (-z)) (-(deriv f 0)) 0:=by
    have H0:HasDerivAt f (deriv f 0) (-(0:ℂ)):=by simpa using H
    simpa only [Function.comp_def,mul_neg,mul_one] using H0.comp (h:=fun z:ℂ=> -z) 0 N
  have J':HasDerivAt f (-(deriv f 0)) 0:=by
    rw [show (fun z:ℂ=>f (-z))=f from funext E] at J
    exact J
  linear_combination (H.unique J')/2

theorem analytic_odd_divide(f:ℂ→ℂ)(A:AnalyticAt ℂ f 0)(O:Function.Odd f):
    ∃g:ℂ→ℂ,AnalyticAt ℂ g 0 ∧ Function.Even g ∧ (∀w,f w=w*g w) ∧ g 0=deriv f 0:=by
  let g:=dslope f 0
  have Z:=odd_zero f O
  have R:∀w,f w=w*g w:=by
    intro w
    simpa only [g,sub_zero,smul_eq_mul] using (sub_smul_dslope_of_zero Z w).symm
  refine ⟨g,A.dslope _,?_,R,by simp [g,dslope_same]⟩
  intro w
  by_cases W:w=0
  · simp [W]
  · have H:=R w
    have J:=R (-w)
    rw [O w] at J
    apply mul_left_cancel₀ W
    linear_combination J+H

theorem analytic_even_divide_two(f:ℂ→ℂ)(A:AnalyticAt ℂ f 0)(E:Function.Even f)(Z:f 0=0):
    ∃g:ℂ→ℂ,AnalyticAt ℂ g 0 ∧ Function.Even g ∧ (∀w,f w=w^2*g w):=by
  let h:=dslope f 0
  have R:∀w,f w=w*h w:=by
    intro w
    simpa only [h,sub_zero,smul_eq_mul] using (sub_smul_dslope_of_zero Z w).symm
  have O:Function.Odd h:=by
    intro w
    by_cases W:w=0
    · subst w
      have D:=even_deriv_zero f A E
      simp [h,dslope_same,D]
    · have X:=R w
      have Y:=R (-w)
      rw [E w] at Y
      apply mul_left_cancel₀ W
      linear_combination Y-X
  obtain ⟨g,H,G,Q,_⟩:=analytic_odd_divide h (A.dslope 0) O
  refine ⟨g,H,G,?_⟩
  intro w
  rw [R,Q]
  ring

/-- Subtract a matching analytic even coefficient and
gain two actual analytic orders, with no formal remainder. -/
theorem analytic_even_cancel(f g:ℂ→ℂ)(A:AnalyticAt ℂ f 0)(B:AnalyticAt ℂ g 0)
    (E:Function.Even f)(F:Function.Even g)(Z:f 0+g 0=0):
    ∃h:ℂ→ℂ,AnalyticAt ℂ h 0 ∧ Function.Even h ∧ (∀w,f w+g w=w^2*h w):=
  analytic_even_divide_two (fun w=>f w+g w) (A.add B) (fun w=>by dsimp only;rw [E w,F w]) Z

#print axioms analytic_odd_divide
#print axioms analytic_even_divide_two
#print axioms analytic_even_cancel
end AdS5CFT4.Perturbative.QSC.Transfer
