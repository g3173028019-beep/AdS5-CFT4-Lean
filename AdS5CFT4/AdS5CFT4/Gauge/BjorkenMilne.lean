import AdS5CFT4.Gauge.TensorZeroStaticIdentity
/-! Genuine nonlinear longitudinal boost-invariant geometry in Milne
coordinates (τ,y,x,z), τ>0. The metric is pulled back from Minkowski
by τ cosh y, τ sinh y; its inverse and Christoffels are derived from
actual coordinate derivatives. No homogeneous-FLRW analogy is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real
abbrev Axis:=Fin 4
abbrev Point:=Axis→ℝ
def shift (X:Point) (i:Axis) (u:ℝ):Point:=fun j=>X j+if j=i then u else 0
def coordPart (f:Point→ℝ) (X:Point) (i:Axis):ℝ:=deriv (fun u=>f (shift X i u)) 0
def cartesian (X:Point) (i:Axis):ℝ:=
  if i=0 then X 0*Real.cosh (X 1) else if i=1 then X 0*Real.sinh (X 1) else X i
def cartJac (X:Point) (a b:Axis):ℝ:=
  if a=0 then if b=0 then Real.cosh (X 1) else if b=1 then X 0*Real.sinh (X 1) else 0
  else if a=1 then if b=0 then Real.sinh (X 1) else if b=1 then X 0*Real.cosh (X 1) else 0
  else if a=b then 1 else 0
theorem cartJac_actual (X:Point) (a b:Axis):
    coordPart (fun Y=>cartesian Y a) X b=cartJac X a b:=by
  fin_cases a <;>fin_cases b <;>norm_num [coordPart,cartesian,shift,cartJac,deriv_const]
  all_goals first
    | exact (((hasDerivAt_id' (0:ℝ)).const_add _).const_mul _).deriv
    | exact (((hasDerivAt_id' (0:ℝ)).const_add _).cosh.const_mul _).deriv
    | exact (((hasDerivAt_id' (0:ℝ)).const_add _).sinh.const_mul _).deriv
    | (left;simpa only [id_eq,add_zero,zero_add,mul_one,one_mul] using ((hasDerivAt_id' (0:ℝ)).const_add (X 1)).cosh.deriv)
    | (left;simpa only [id_eq,add_zero,zero_add,mul_one,one_mul] using ((hasDerivAt_id' (0:ℝ)).const_add (X 1)).sinh.deriv)
def minkSign (i:Axis):ℝ:=if i=0 then -1 else 1
def pullMetric (X:Point) (i j:Axis):ℝ:=∑a:Axis,minkSign a*cartJac X a i*cartJac X a j
def metric (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then -1 else if i=1 then (X 0)^2 else 1 else 0
def inverse (X:Point) (i j:Axis):ℝ:=
  if i=j then if i=0 then -1 else if i=1 then 1/(X 0)^2 else 1 else 0
theorem metric_actual (X:Point) (i j:Axis):pullMetric X i j=metric X i j:=by
  have H:=Real.cosh_sq_sub_sinh_sq (X 1)
  fin_cases i <;>fin_cases j <;>simp [pullMetric,minkSign,cartJac,metric,Fin.sum_univ_succ] <;>try ring
  · nlinarith
  · linear_combination (X 0)^2*H
theorem true_inverse (X:Point) (h:0<X 0) (i j:Axis):
    (∑a:Axis,metric X i a*inverse X a j)=if i=j then 1 else 0:=by
  fin_cases i <;>fin_cases j <;>simp [metric,inverse,Fin.sum_univ_succ,h.ne'] <;>field_simp [h.ne']
theorem metric_partial (X:Point) (d i j:Axis):
    coordPart (fun Y=>metric Y i j) X d=if d=0∧i=1∧j=1 then 2*X 0 else 0:=by
  fin_cases d <;>fin_cases i <;>fin_cases j <;>norm_num [coordPart,metric,shift,deriv_const]
  all_goals
    have A:=((hasDerivAt_id' (0:ℝ)).const_add (X 0)).pow 2
    simpa [add_comm] using A.deriv
def conn (X:Point) (a b c:Axis):ℝ:=
  (1/2)*∑d:Axis,inverse X a d*(coordPart (fun Y=>metric Y d c) X b+
    coordPart (fun Y=>metric Y d b) X c-coordPart (fun Y=>metric Y b c) X d)
theorem conn_actual (X:Point) (h:0<X 0) (a b c:Axis):
    conn X a b c=(if a=0∧b=1∧c=1 then X 0 else 0)+
    (if a=1∧((b=0∧c=1)∨(b=1∧c=0)) then 1/X 0 else 0):=by
  unfold conn;simp_rw [metric_partial]
  fin_cases a <;>fin_cases b <;>fin_cases c <;>simp [inverse,Fin.sum_univ_succ] <;>try ring
  all_goals field_simp [h.ne'] <;>ring
#print axioms cartJac_actual
#print axioms metric_actual
#print axioms conn_actual
end AdS5CFT4.Gauge.Bjorken
