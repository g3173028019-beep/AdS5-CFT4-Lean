import AdS5CFT4.Protected.UpliftSphereProjection
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! # The untraced five-form scalar current is traceless for an actual unimodular curve
Use the true Fréchet derivative of the determinant as an alternating
multilinear function of six rows. No assumption Tr(T⁻¹T′)=0 or field
equation is put in by hand. Interior pointwise differentiability suffices. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators
set_option maxRecDepth 3000
def detRows:ContinuousMultilinearMap ℝ (fun _:Axis=>Vec) ℝ where
  toMultilinearMap:=Matrix.detRowAlternating.toMultilinearMap
  cont:=by
    change Continuous (fun x:Mat=>x.det)
    fun_prop
attribute [local irreducible] Matrix.detRowAlternating
lemma detRows_apply (A:Axis→Vec):detRows A=(Matrix.of A).det:=rfl
def dotT (T:ℝ→Mat) (r:ℝ):Mat:=fun i j=>deriv (fun s=>T s i j) r
def regular (T:ℝ→Mat) (r:ℝ):Prop:=∀ i j,DifferentiableAt ℝ (fun s=>T s i j) r
def current (h:ℝ→ℝ) (T:ℝ→Mat) (r:ℝ):Mat:=h r • ((T r)⁻¹*dotT T r)
private lemma row_mul (C A:Mat) (j:Axis):(C*A) j=∑ k,C j k • A k:=by
  ext i;simp [Matrix.mul_apply,Finset.sum_apply]
lemma rows (A D:Mat) (i:Axis):detRows (Function.update (fun i j=>A i j) i (fun j=>D i j))=(A.updateRow i (D i)).det:=by
  rw [detRows_apply];apply congrArg Matrix.det;ext u v
  change Function.update (fun a b=>A a b) i (fun b=>D i b) u v=(A.updateRow i (D i)) u v
  by_cases e:u=i
  · subst u;rw [Function.update_self,Matrix.updateRow_self]
  · rw [Function.update_of_ne e,Matrix.updateRow_ne e]
theorem jacobi (T:ℝ→Mat) {r:ℝ} (g:regular T r) (unit:(T r).det≠0):
    HasDerivAt (fun s=>(T s).det) ((T r).det*((T r)⁻¹*dotT T r).trace) r:=by
  let A:=T r;let D:=dotT T r;let C:=D*A⁻¹
  have U:IsUnit A.det:=isUnit_iff_ne_zero.mpr unit
  have recover:C*A=D:=by unfold C;rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul A U,Matrix.mul_one]
  have d:HasDerivAt (fun s:ℝ=>fun i:Axis=>fun j:Axis=>T s i j) (fun i:Axis=>fun j:Axis=>D i j) r:=
    hasDerivAt_pi.mpr (fun i=>hasDerivAt_pi.mpr (fun j=>(g i j).hasDerivAt))
  have K:=(detRows.hasFDerivAt (fun i j=>A i j)).comp_hasDerivAt r d
  have j:(detRows.linearDeriv (fun i j=>A i j)) (fun i j=>D i j)=A.det*(A⁻¹*D).trace:=by
    rw [ContinuousMultilinearMap.linearDeriv_apply];simp_rw [rows]
    have h (i:Axis):(A.updateRow i (D i)).det=C i i*A.det:=by
      have hrow:D i=∑ k,C i k • A k:=by rw [←recover,row_mul]
      rw [hrow,Matrix.det_updateRow_sum];rfl
    simp_rw [h];change (∑ i,C i i*A.det)=_
    rw [←Finset.sum_mul,mul_comm,Matrix.trace_mul_comm];rfl
  change HasDerivAt (fun s=>(T s).det) (A.det*(A⁻¹*D).trace) r
  rw [←j]
  convert K using 1
  funext s;unfold Function.comp;rw [detRows_apply];rfl
theorem literal_current_trace {T:ℝ→Mat} (h:ℝ→ℝ) {r:ℝ} (g:regular T r) (detOne:∀ s,(T s).det=1):
    (current h T r).trace=0:=by
  have K:=jacobi T g (by rw [detOne];norm_num)
  have C:(fun s=>(T s).det)=fun _=>1:=funext detOne
  rw [C,detOne r,one_mul] at K
  have Z:((T r)⁻¹*dotT T r).trace=0:=by simpa using K.deriv.symm
  rw [current,trace_smul,Z,smul_zero]
theorem literal_current_divergence {T:ℝ→Mat} (h:ℝ→ℝ) {r:ℝ}
    (g:∀ s,regular T s) (detOne:∀ s,(T s).det=1) (gd:regular (current h T) r):
    (dotT (current h T) r).trace=0:=by
  have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun (i:Axis) _=>(gd i i).hasDerivAt)
  change HasDerivAt (fun s=>(current h T s).trace) (dotT (current h T) r).trace r at H
  have Z:(fun s=>(current h T s).trace)=(fun _=>0):=funext (fun s=>literal_current_trace h (g s) detOne)
  rw [Z] at H;simpa using H.deriv.symm
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.jacobi
#print axioms AdS5CFT4.Protected.Uplift.literal_current_divergence
