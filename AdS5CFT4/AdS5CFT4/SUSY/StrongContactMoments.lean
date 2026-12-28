import AdS5CFT4.SUSY.StrongContourMeasure

/-! # Exact four-dimensional integrated functional on finite contact polynomials
Rising-factorial moments on the three constrained Mellin legs give a
closed finite formula. In particular they yield the actual degree-two
and degree-three stringy contact basis functions, not a fit of values
at selected Mellin variables. -/
open MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.StrongIntegrated

structure Mark where
  coeff:ℂ
  i:ℕ
  j:ℕ
  k:ℕ

def evaluate : List Mark→Amp
  | []=>fun _ _ _↦0
  | m::ms=>fun p q r↦m.coeff*marked m.i m.j m.k p q r+evaluate ms p q r

def momentSum : List Mark→ℂ
  | []=>0
  | m::ms=>m.coeff*(-(1/2:ℂ)*(weight m.i m.j m.k:ℂ))+momentSum ms

theorem contact_action (l:List Mark):absolute (evaluate l) ∧ contour (evaluate l)=momentSum l := by
  induction l with
  | nil=>
    have A:absolute (evaluate []) := by unfold absolute obs evaluate;simpa only [mul_zero,Pi.zero_def] using (integrable_zero (ℝ×ℝ) ℂ (volume.prod volume))
    exact ⟨A,by unfold contour evaluate momentSum;simp⟩
  | cons m l ih=>
    have H:=scale_abs (mark_abs m.i m.j m.k) m.coeff
    exact ⟨add_abs H ih.1,by unfold evaluate momentSum;rw [add_value H ih.1,scale_value (mark_abs _ _ _),mark_value,ih.2]⟩

def quadratic : Amp:=fun p q r↦(2*p)^2+(2*q)^2+(2*r)^2
def cubic : Amp:=fun p q r↦(2*p)*(2*q)*(2*r)

def S2:List Mark:=[⟨4,2,0,0⟩,⟨4,0,2,0⟩,⟨4,0,0,2⟩,⟨-4,1,0,0⟩,⟨-4,0,1,0⟩,⟨-4,0,0,1⟩]
def S3:List Mark:=[⟨8,1,1,1⟩]

theorem derivative_four_contact : contour quadratic= -(2/35:ℂ):=by
  have Q:quadratic=evaluate S2:=by funext p q r;simp [quadratic,evaluate,S2,marked,rise];ring
  rw [Q,(contact_action S2).2];norm_num [S2,momentSum,weight]
theorem derivative_six_contact : contour cubic= -(4/35:ℂ):=by
  have Q:cubic=evaluate S3:=by funext p q r;simp [cubic,evaluate,S3,marked,rise];ring
  rw [Q,(contact_action S3).2];norm_num [S3,momentSum,weight]

#print axioms contact_action
#print axioms derivative_four_contact
#print axioms derivative_six_contact
end AdS5CFT4.SUSY.StrongIntegrated
