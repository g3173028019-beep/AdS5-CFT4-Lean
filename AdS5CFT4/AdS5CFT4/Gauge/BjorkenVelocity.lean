import AdS5CFT4.Gauge.BjorkenMilne
/-! Actual Bjorken velocity congruence in the pulled-back Milne geometry.
Covariant gradient, expansion, acceleration, shear and vorticity are
computed from the original connection. The shear convention is the
BRSSS convention with the symmetric derivative doubled. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real
def velocity (X:Point) (i:Axis):ℝ:=if i=0 then 1 else 0
def gradU (X:Point) (a b:Axis):ℝ:=
  coordPart (fun Y=>velocity Y b) X a+∑c:Axis,conn X b a c*velocity X c
theorem unit_velocity (X:Point):∑i:Axis,∑j:Axis,metric X i j*velocity X i*velocity X j= -1:=by
  norm_num [metric,velocity,Fin.sum_univ_succ]
theorem grad_actual (X:Point) (h:0<X 0) (a b:Axis):
    gradU X a b=if a=1∧b=1 then 1/X 0 else 0:=by
  unfold gradU
  have D:coordPart (fun Y=>velocity Y b) X a=0:=by unfold coordPart velocity;simp
  rw [D,zero_add];simp_rw [conn_actual X h]
  fin_cases a <;>fin_cases b <;>norm_num [velocity,Fin.sum_univ_succ]
def expansion (X:Point):ℝ:=∑a:Axis,gradU X a a
theorem expansion_actual (X:Point) (h:0<X 0):expansion X=1/X 0:=by unfold expansion;simp_rw [grad_actual X h];norm_num [Fin.sum_univ_succ]
def acceleration (X:Point) (i:Axis):ℝ:=∑a:Axis,velocity X a*gradU X a i
theorem acceleration_zero (X:Point) (h:0<X 0) (i:Axis):acceleration X i=0:=by
  unfold acceleration;simp_rw [grad_actual X h];fin_cases i <;>norm_num [velocity,Fin.sum_univ_succ]
def projector (X:Point) (i j:Axis):ℝ:=inverse X i j+velocity X i*velocity X j
def projectorDiag (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then 0 else if i=1 then 1/(X 0)^2 else 1 else 0
theorem projector_exact (X:Point) (i j:Axis):projector X i j=projectorDiag X i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [projector,projectorDiag,inverse,velocity]
def symmetricGrad (X:Point) (i j:Axis):ℝ:=
  ∑a:Axis,(projector X i a*gradU X a j+projector X j a*gradU X a i)
def shear (X:Point) (i j:Axis):ℝ:=symmetricGrad X i j-(2/3)*projector X i j*expansion X
def vorticity (X:Point) (i j:Axis):ℝ:=
  (1/2)*∑a:Axis,(projector X i a*gradU X a j-projector X j a*gradU X a i)
theorem vorticity_zero (X:Point) (h:0<X 0) (i j:Axis):vorticity X i j=0:=by
  unfold vorticity;simp_rw [projector_exact,grad_actual X h]
  fin_cases i <;>fin_cases j <;>norm_num [projectorDiag,Fin.sum_univ_succ]
def shearDiag (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then 0 else if i=1 then 4/(3*(X 0)^3) else -2/(3*X 0) else 0
theorem shear_actual (X:Point) (h:0<X 0) (i j:Axis):shear X i j=shearDiag X i j:=by
  unfold shear symmetricGrad;rw [expansion_actual X h];simp_rw [projector_exact,grad_actual X h]
  fin_cases i <;>fin_cases j <;>norm_num [shearDiag,projectorDiag,Fin.sum_univ_succ] <;>field_simp [h.ne'] <;>ring
theorem shear_trace (X:Point) (h:0<X 0):
    ∑i:Axis,∑j:Axis,metric X i j*shear X i j=0:=by
  simp_rw [shear_actual X h];norm_num [metric,shearDiag,Fin.sum_univ_succ]
  field_simp [h.ne'] <;>ring
#print axioms expansion_actual
#print axioms shear_actual
#print axioms vorticity_zero
end AdS5CFT4.Gauge.Bjorken
