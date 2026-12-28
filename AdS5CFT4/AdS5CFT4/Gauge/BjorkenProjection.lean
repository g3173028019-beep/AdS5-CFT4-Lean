import AdS5CFT4.Gauge.BjorkenSecondGradient
/-! Actual spacelike symmetric-traceless projection in the Milne
frame. The convective derivative is already projected, while the
quadratic shear source requires a nontrivial trace subtraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
def mixedProjector (X:Point) (i a:Axis):ℝ:=∑b:Axis,projector X i b*metric X b a
def lowerProjector (X:Point) (a b:Axis):ℝ:=∑i:Axis,∑j:Axis,metric X a i*metric X b j*projector X i j
theorem mixedProjector_actual (X:Point) (h:0<X 0) (i a:Axis):
    mixedProjector X i a=if i=a∧i≠0 then 1 else 0:=by
  unfold mixedProjector;simp_rw [projector_exact]
  fin_cases i <;>fin_cases a <;>norm_num [projectorDiag,metric,Fin.sum_univ_succ] <;>field_simp [h.ne']
theorem lowerProjector_actual (X:Point) (h:0<X 0) (a b:Axis):
    lowerProjector X a b=if a=b∧a≠0 then metric X a b else 0:=by
  unfold lowerProjector;simp_rw [projector_exact]
  fin_cases a <;>fin_cases b <;>norm_num [projectorDiag,metric,Fin.sum_univ_succ] <;>field_simp [h.ne'] <;>ring
def stf (X:Point) (S:Axis→Axis→ℝ) (i j:Axis):ℝ:=
  (1/2)*∑a:Axis,∑b:Axis,(mixedProjector X i a*mixedProjector X j b+
    mixedProjector X j a*mixedProjector X i b)*S a b
  -projector X i j*(∑a:Axis,∑b:Axis,lowerProjector X a b*S a b)/3
theorem convective_stf (X:Point) (h:0<X 0) (i j:Axis):stf X (convectiveShear X) i j=convectiveShear X i j:=by
  unfold stf
  simp_rw [mixedProjector_actual X h,lowerProjector_actual X h,projector_exact,convective_actual X h]
  fin_cases i <;>fin_cases j <;>norm_num [metric,projectorDiag,convectiveDiag,Fin.sum_univ_succ] <;>field_simp [h.ne'] <;>ring
theorem square_stf (X:Point) (h:0<X 0) (i j:Axis):stf X (shearSquare X) i j=quadraticTensor X i j:=by
  rw [quadratic_actual X h];unfold stf
  simp_rw [mixedProjector_actual X h,lowerProjector_actual X h,projector_exact,shearSquare_actual X h]
  fin_cases i <;>fin_cases j <;>norm_num [metric,projectorDiag,shearSquareDiag,quadraticDiag,Fin.sum_univ_succ] <;>field_simp [h.ne'] <;>ring
#print axioms convective_stf
#print axioms square_stf
end AdS5CFT4.Gauge.Bjorken
