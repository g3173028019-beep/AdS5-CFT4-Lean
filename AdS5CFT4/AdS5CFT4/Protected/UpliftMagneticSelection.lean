import AdS5CFT4.Protected.UpliftScalarGradient
/-! # Pullback of the magnetic five-form to a radial cartesian/one-angle six-sheet
The actual two A=0 terms of hep-th/0003103 (4) each contain four or five
angular one-forms dµ: under the embedding with only one varying physical
angular coordinate all four pulled-back covectors are proportional. This holds
on arbitrary five tangent slots (not just coordinate axes), at every point,
so their differentiated pullback vanishes too. We use the given Hodge-dual
uplift formula; the nonlinear ten-dimensional Hodge star is not rederived. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators
abbrev Legs:=Fin 5→ℝ
/-- Determinant evaluating dµ¹∧dµ²∧dµ³∧dµ⁴∧ω on five arbitrary tangents.
The first four rows are the actual four components of the same angular velocity
times dθ on the five tangents; the fifth covector can be radial or angular. -/
def angularWedge (a b c d:ℝ) (theta last:Legs):ℝ:=
  (Matrix.of ![a • theta,b • theta,c • theta,d • theta,last]).det
lemma four_angular (a b c d:ℝ) (theta last:Legs):angularWedge a b c d theta last=0:=by
  let base:Matrix (Fin 5) (Fin 5) ℝ:= Matrix.of ![theta,theta,theta,theta,last]
  let w:Legs:=![a,b,c,d,1]
  have z:base.det=0:=Matrix.det_zero_of_row_eq (i:=(0:Fin 5)) (j:=1) (by decide) (by rfl)
  have e:Matrix.of ![a • theta,b • theta,c • theta,d • theta,last]=
      Matrix.of (fun i j=>w i*base i j):=by
    ext i j;fin_cases i <;> simp [base,w,Matrix.of_apply]
  rw [angularWedge,e,Matrix.det_mul_column,z,mul_zero]
def eps (p:Equiv.Perm Axis):ℝ:=if p.sign=1 then 1 else -1
/-- The actual ε contraction in (4), evaluated on the same pulled-back five legs.
v = dµ/dθ and P = dT/dr at that physical point. No normalization or
equation for T (including Δ≠0) is needed to prove this slot vanishes. -/
def magneticFive (g:ℝ) (T P:Mat) (u v:Vec) (theta dr:Legs):ℝ:=
  (∑ p:Equiv.Perm Axis, eps p*(
    g⁻¹^4*U T u/(delta T u)^2*u (p 5)*
      angularWedge (v (p 0)) (v (p 1)) (v (p 2)) (v (p 3)) theta (v (p 4) • theta)
    -5*g⁻¹^4/(delta T u)^2*∑ j:Axis,∑ k:Axis,
      T (p 5) k*u j*u k*
        angularWedge (v (p 0)) (v (p 1)) (v (p 2)) (v (p 3)) theta (P (p 4) j • dr)))/120
theorem magnetic_pulls_to_zero (g:ℝ) (T P:Mat) (u v:Vec) (theta dr:Legs):
    magneticFive g T P u v theta dr=0:=by simp [magneticFive,four_angular]
theorem magnetic_pullback_deriv (g:ℝ) (T P:ℝ→Mat) (u v:ℝ→Vec) (theta dr:ℝ→Legs) (s:ℝ):
    deriv (fun x=>magneticFive g (T x) (P x) (u x) (v x) (theta x) (dr x)) s=0:=by
  simp only [magnetic_pulls_to_zero,deriv_const]
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.magnetic_pulls_to_zero
