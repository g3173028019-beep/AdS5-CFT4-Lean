import AdS5CFT4.Moduli.RadialAnnulusReduction
/-! Exact symmetric Dirichlet-to-Neumann readout whenever a
positive actual reference solution is available. The off-diagonal
entry follows from the computed unit Wronskian, not assumed
reciprocity. Finite endpoints, no normalization at infinity. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Matrix
open scoped Matrix

def leftResponse {nu q:ℝ}(F:PositiveSolution nu q)(a b:ℝ):ℝ:=
  -F.d a/F.val a+F.val b/((F.val a)^2*secondaryV F a b)
def rightResponse {nu q:ℝ}(F:PositiveSolution nu q)(a b:ℝ):ℝ:=
  secondaryD F a b/secondaryV F a b
def crossResponse {nu q:ℝ}(F:PositiveSolution nu q)(a b:ℝ):ℝ:=
  1/(F.val a*secondaryV F a b)

theorem positive_cross_response {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b):
    0<crossResponse F a b:=by
  unfold crossResponse
  have:=F.pos a
  have:=secondary_right_positive F ab
  positivity

theorem actual_interpolating_flux {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b)(A B:ℝ):
    -(interpolate F a b A B).d a=leftResponse F a b*A-crossResponse F a b*B ∧
      (interpolate F a b A B).d b=rightResponse F a b*B-crossResponse F a b*A:=by
  have wp:=secondary_right_positive F ab
  have hp:=F.pos a
  constructor
  · change -(A/F.val a*F.d a+(B-A*F.val b/F.val a)/secondaryV F a b*secondaryD F a a)=_
    rw [(secondary_left_value F a).2]
    unfold leftResponse crossResponse
    field_simp [hp.ne',wp.ne'] <;>ring
  · change A/F.val a*F.d b+(B-A*F.val b/F.val a)/secondaryV F a b*secondaryD F a b=_
    have D:F.d b=(F.val b*secondaryD F a b-1)/secondaryV F a b:=by
      apply (eq_div_iff wp.ne').mpr
      linarith [actual_unit_wronskian F a b]
    rw [D]
    unfold rightResponse crossResponse
    field_simp [hp.ne',wp.ne'] <;>ring

def generalDtN {nu q:ℝ}(F:PositiveSolution nu q)(a b:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![leftResponse F a b,-crossResponse F a b;-crossResponse F a b,rightResponse F a b]

theorem true_matrix_flux {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b)(A B:ℝ):
    generalDtN F a b *ᵥ ![A,B]=![-(interpolate F a b A B).d a,(interpolate F a b A B).d b]:=by
  obtain ⟨h1,h2⟩:=actual_interpolating_flux F ab A B
  rw [h1,h2]
  ext i
  fin_cases i <;>simp [generalDtN,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>ring

theorem actual_matrix_energy {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b)(A B:ℝ):
    subtractedAction nu q a b (interpolate F a b A B).toProfile=
      ![A,B] ⬝ᵥ (generalDtN F a b *ᵥ ![A,B]):=by
  rw [actual_solution_boundary,true_matrix_flux F ab]
  obtain ⟨ha,hb⟩:=true_interpolating_endpoints F ab A B
  rw [ha,hb]
  simp [dotProduct,Fin.sum_univ_two]
  ring

theorem actual_scalar_energy {nu q a b:ℝ}(F:PositiveSolution nu q)(ab:a<b)(A B:ℝ):
    subtractedAction nu q a b (interpolate F a b A B).toProfile=
      leftResponse F a b*A^2+rightResponse F a b*B^2-2*crossResponse F a b*A*B:=by
  rw [actual_solution_boundary]
  obtain ⟨ha,hb⟩:=true_interpolating_endpoints F ab A B
  obtain ⟨h1,h2⟩:=actual_interpolating_flux F ab A B
  rw [ha,hb,h2]
  have E:(interpolate F a b A B).d a= -(leftResponse F a b*A-crossResponse F a b*B):=by linarith
  rw [E]
  ring

#print axioms positive_cross_response
#print axioms actual_interpolating_flux
#print axioms true_matrix_flux
#print axioms actual_matrix_energy
end AdS5CFT4.Moduli.RadialAnnulus
