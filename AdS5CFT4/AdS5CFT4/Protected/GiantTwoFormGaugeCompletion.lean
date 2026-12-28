import AdS5CFT4.Protected.GiantTwoFormSourceEuler
/-! Gauge completion in the selected real brane chart. The original
NS shift is exact at the DBI determinant level. The RR shift needs
the C₄ Page-potential transformation δC₄=−Λ_RR∧H
in this asymmetric WZ convention (physical input), not a
standalone invariance of C₂∧Fcal. Its actual local coefficient and
remaining boundary term are evaluated. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantTwoForm
open GiantFluct GiantBI
open Real Matrix

theorem exact_NS_shift(α y f v b β c γ amp l l1:ℝ):
 originalAction α y (f-l) (v-l1) (b+l1) (β+l) c γ amp=
 originalAction α y f v b β c γ amp:=by
 unfold originalAction
 rw [show v-l1+(b+l1)=v+b by ring,show f-l+(β+l)=f+β by ring]

theorem quadratic_NS_shift(y f v b β c γ l l1:ℝ):
 quadratic y (f-l) (v-l1) (b+l1) (β+l) c γ=quadratic y f v b β c γ:=by
 unfold quadratic;ring

theorem source_RR_shift(y f v b β c γ m m1:ℝ):
 quadratic y f v b β (c+m1) (γ+m)-quadratic y f v b β c γ=
 -2*(m1*(f+β)+m*(v+b)):=by
 unfold quadratic;ring

/-- Actual increasing component of Λ∧H on the η axis of the
physical oriented body frame.  H_{023}=−2(β′−b). -/
def lambdaAxis(m:ℝ):Fin 4→ℝ:=![0,m,0,0]
def three023(h:ℝ):ℝ:= -2*h
def wedge13(v:Fin 4→ℝ)(h123 h023 h013 h012:ℝ):ℝ:=
 v 0*h123-v 1*h023+v 2*h013-v 3*h012
def pageC4Shift(m β1 b:ℝ):ℝ:= -wedge13 (lambdaAxis m) 0 (three023 (β1-b)) 0 0

lemma actual_page_shift(m β1 b:ℝ):pageC4Shift m β1 b= -2*m*(β1-b):=by
 simp [pageC4Shift,wedge13,lambdaAxis,three023];ring

theorem completed_RR_boundary(y f v b β c γ m m1 β1:ℝ):
 quadratic y f v b β (c+m1) (γ+m)-quadratic y f v b β c γ+
 pageC4Shift m β1 b= -2*(m1*(f+β)+m*(v+β1)):=by
 rw [source_RR_shift,actual_page_shift]
 ring

theorem actual_RR_total_derivative(y:ℝ)(f β m:ℝ→ℝ)(v β1 m1 b c γ t:ℝ)
 (hf:HasDerivAt f v t)(hβ:HasDerivAt β β1 t)(hm:HasDerivAt m m1 t):
 quadratic y (f t) v b (β t) (c+m1) (γ+m t)-quadratic y (f t) v b (β t) c γ+
 pageC4Shift (m t) β1 b=deriv (fun r=>-2*(m r*(f r+β r))) t:=by
 rw [completed_RR_boundary]
 simpa only [Pi.mul_apply,Pi.add_apply] using ((hm.mul (hf.add hβ)).const_mul (-2)).deriv.symm

theorem invariant_mode_drive{y:ℝ}(hy:0<y)(b1 β2 c γ1 l2 m1:ℝ):
 ((β2+l2)-(b1+l2))+2/y*((γ1+m1)-(c+m1))=
 (β2-b1)+2/y*(γ1-c):=by ring

#print axioms exact_NS_shift
#print axioms actual_RR_total_derivative
#print axioms invariant_mode_drive
end AdS5CFT4.Protected.GiantTwoForm
