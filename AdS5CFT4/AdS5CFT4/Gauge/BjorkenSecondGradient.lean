import AdS5CFT4.Gauge.BjorkenVelocity
import AdS5CFT4.Gauge.BjorkenCurvature
/-! Actual second-gradient kinematics in the Milne frame. The
convective derivative includes BOTH connection terms on the
contravariant shear tensor; the quadratic source is its true
spacelike traceless projection. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Filter Set
open scoped Topology
theorem shear_time_partial (X:Point) (h:0<X 0) (i j:Axis):
    coordPart (fun Y=>shear Y i j) X 0=
    if i=j then if i=0 then 0 else if i=1 then -4/(X 0)^4 else 2/(3*(X 0)^2) else 0:=by
  have E:(fun u=>shear (shift X 0 u) i j)=ᶠ[𝓝 0] (fun u=>shearDiag (shift X 0 u) i j):=by
    filter_upwards [shift_time_pos X h 0] with u hu;exact shear_actual (shift X 0 u) hu i j
  unfold coordPart;rw [E.deriv_eq]
  have A:HasDerivAt (fun u:ℝ=>X 0+u) 1 0:=(hasDerivAt_id' 0).const_add _
  have B:HasDerivAt (fun u:ℝ=>4/(3*(X 0+u)^3)) (-4/(X 0)^4) 0:=by
    apply ((hasDerivAt_const 0 (4:ℝ)).fun_div ((A.pow 3).const_mul 3) (by simp [h.ne'])).congr_deriv
    simp only [Pi.pow_apply,add_zero,mul_one,zero_mul,zero_sub]
    field_simp [h.ne'] <;>ring
  have C:HasDerivAt (fun u:ℝ=>-2/(3*(X 0+u))) (2/(3*(X 0)^2)) 0:=by
    apply ((hasDerivAt_const 0 (-2:ℝ)).fun_div (A.const_mul 3) (by simp [h.ne'])).congr_deriv
    simp only [Pi.pow_apply,add_zero,mul_one,zero_mul,zero_sub];field_simp [h.ne'] <;>ring
  fin_cases i <;>fin_cases j <;>norm_num [shearDiag,shift,deriv_const] <;>first | exact B.deriv | exact C.deriv
def convectiveShear (X:Point) (i j:Axis):ℝ:=
  ∑a:Axis,velocity X a*(coordPart (fun Y=>shear Y i j) X a+
    ∑b:Axis,(conn X i a b*shear X b j+conn X j a b*shear X i b))
def convectiveDiag (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then 0 else if i=1 then -4/(3*(X 0)^4) else 2/(3*(X 0)^2) else 0
theorem convective_actual (X:Point) (h:0<X 0) (i j:Axis):convectiveShear X i j=convectiveDiag X i j:=by
  unfold convectiveShear;norm_num [Fin.sum_univ_succ,velocity]
  simp_rw [shear_time_partial X h,conn_actual X h,shear_actual X h]
  fin_cases i <;>fin_cases j <;>norm_num [convectiveDiag,shearDiag] <;>field_simp [h.ne'] <;>ring
theorem convective_trace (X:Point) (h:0<X 0):
    ∑i:Axis,∑j:Axis,metric X i j*convectiveShear X i j=0:=by
  simp_rw [convective_actual X h];norm_num [metric,convectiveDiag,Fin.sum_univ_succ];field_simp [h.ne'] <;>ring
def relaxationTensor (X:Point) (i j:Axis):ℝ:=
  convectiveShear X i j+expansion X/3*shear X i j
def relaxationDiag (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then 0 else if i=1 then -8/(9*(X 0)^4) else 4/(9*(X 0)^2) else 0
theorem relaxation_actual (X:Point) (h:0<X 0) (i j:Axis):relaxationTensor X i j=relaxationDiag X i j:=by
  unfold relaxationTensor;rw [convective_actual X h,expansion_actual X h,shear_actual X h]
  fin_cases i <;>fin_cases j <;>norm_num [convectiveDiag,shearDiag,relaxationDiag] <;>field_simp [h.ne'] <;>ring
def shearSquare (X:Point) (i j:Axis):ℝ:=∑a:Axis,∑b:Axis,shear X i a*metric X a b*shear X b j
def shearSquareDiag (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then 0 else if i=1 then 16/(9*(X 0)^4) else 4/(9*(X 0)^2) else 0
theorem shearSquare_actual (X:Point) (h:0<X 0) (i j:Axis):shearSquare X i j=shearSquareDiag X i j:=by
  unfold shearSquare;simp_rw [shear_actual X h]
  fin_cases i <;>fin_cases j <;>norm_num [shearDiag,metric,shearSquareDiag,Fin.sum_univ_succ] <;>field_simp [h.ne'] <;>ring
def shearSquareTrace (X:Point):ℝ:=∑a:Axis,∑b:Axis,metric X a b*shearSquare X a b
theorem shearSquare_trace (X:Point) (h:0<X 0):shearSquareTrace X=8/(3*(X 0)^2):=by
  unfold shearSquareTrace;simp_rw [shearSquare_actual X h]
  norm_num [metric,shearSquareDiag,Fin.sum_univ_succ]
  field_simp [h.ne'] <;>ring
def quadraticTensor (X:Point) (i j:Axis):ℝ:=shearSquare X i j-projector X i j*shearSquareTrace X/3
def quadraticDiag (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then 0 else if i=1 then 8/(9*(X 0)^4) else -4/(9*(X 0)^2) else 0
theorem quadratic_actual (X:Point) (h:0<X 0) (i j:Axis):quadraticTensor X i j=quadraticDiag X i j:=by
  unfold quadraticTensor;rw [shearSquare_actual X h,shearSquare_trace X h,projector_exact]
  fin_cases i <;>fin_cases j <;>norm_num [shearSquareDiag,projectorDiag,quadraticDiag] <;>field_simp [h.ne'] <;>ring
#print axioms convective_actual
#print axioms relaxation_actual
#print axioms quadratic_actual
end AdS5CFT4.Gauge.Bjorken
