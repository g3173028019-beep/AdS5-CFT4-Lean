import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # The measured fourth logarithmic cumulant at an even source
Only the first derivative is required to vanish at the evaluation
point. These are actual derivatives on a neighborhood. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SphereFourth

private theorem quotient {f g:ℝ→ℝ}{x f' g':ℝ}(df:HasDerivAt f f' x)(dg:HasDerivAt g g' x)(h:f x≠0):
    HasDerivAt (fun y↦g y/f y) (g'/f x-(g x/f x)*(f'/f x)) x := by
  apply (dg.fun_div df h).congr_deriv;field_simp <;> ring

theorem log_fourth_jet {f f1 f2 f3 f4:ℝ→ℝ}{x:ℝ}(v:f1 x=0)
    (ds:∀ᶠ y in 𝓝 x,HasDerivAt f (f1 y) y ∧ HasDerivAt f1 (f2 y) y ∧
      HasDerivAt f2 (f3 y) y ∧ HasDerivAt f3 (f4 y) y ∧ f y≠0) :
    iteratedDeriv 4 (fun y↦log (f y)) x=f4 x/f x-3*(f2 x/f x)^2 := by
  let q1:=fun y↦f1 y/f y;let q2:=fun y↦f2 y/f y;let q3:=fun y↦f3 y/f y;let q4:=fun y↦f4 y/f y
  let k2:=fun y↦q2 y-q1 y^2
  let k3:=fun y↦q3 y-3*q1 y*q2 y+2*q1 y^3
  have R:∀ᶠ y in 𝓝 x,HasDerivAt q1 (q2 y-q1 y*q1 y) y ∧
        HasDerivAt q2 (q3 y-q2 y*q1 y) y ∧ HasDerivAt q3 (q4 y-q3 y*q1 y) y := by
    filter_upwards [ds] with y D
    exact ⟨quotient D.1 D.2.1 D.2.2.2.2,quotient D.1 D.2.2.1 D.2.2.2.2,
      quotient D.1 D.2.2.2.1 D.2.2.2.2⟩
  have J:deriv (fun y↦log (f y))=ᶠ[𝓝 x] q1 := by
    filter_upwards [ds] with y D;exact (D.1.log D.2.2.2.2).deriv
  have K:deriv (deriv (fun y↦log (f y)))=ᶠ[𝓝 x] k2 := by
    apply J.deriv.trans;filter_upwards [R] with y d
    simpa only [k2,sq] using d.1.deriv
  have H:deriv (deriv (deriv (fun y↦log (f y))))=ᶠ[𝓝 x] k3 := by
    apply K.deriv.trans;filter_upwards [R] with y d
    apply HasDerivAt.deriv
    apply (d.2.1.fun_sub (d.1.pow 2)).congr_deriv
    unfold k3;ring
  have d:=R.self_of_nhds
  have W:=((d.2.2.fun_sub ((d.1.const_mul 3).fun_mul d.2.1)).fun_add ((d.1.pow 3).const_mul 2))
  have Q:q1 x=0:=by unfold q1;rw [v,zero_div]
  rw [show iteratedDeriv 4 (fun y↦log (f y)) x=deriv (deriv (deriv (deriv (fun y↦log (f y))))) x by rw [iteratedDeriv_eq_iterate];rfl,H.deriv_eq]
  apply HasDerivAt.deriv
  apply W.congr_deriv
  simp only [Q,Pi.pow_apply,Q];change _=q4 x-3*(q2 x)^2;ring

#print axioms log_fourth_jet
end AdS5CFT4.SUSY.SphereFourth
