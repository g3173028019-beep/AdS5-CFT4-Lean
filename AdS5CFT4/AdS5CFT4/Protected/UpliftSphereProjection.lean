import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
/-! # Resolving the full angular information in a five-form Bianchi component
The test is on the real S⁵ and its actual tangent hyperplanes. No symmetry
of the angular coefficient matrix is assumed. Checking arbitrary angular
positions and tangents kills precisely the traceless matrix, not its trace. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open Matrix BigOperators
abbrev Axis:=Fin 6
abbrev Vec:=Axis→ℝ
abbrev Mat:=Matrix Axis Axis ℝ
def dot (v u:Vec):ℝ:=∑ i,v i*u i
def read (A:Mat) (v u:Vec):ℝ:=dot v (A*ᵥu)
def axis (i:Axis):Vec:=Pi.single i 1
def isSphere (u:Vec):Prop:=dot u u=1
def tangent (u v:Vec):Prop:=dot u v=0
def angularZero (A:Mat):Prop:=∀ u,isSphere u→∀ v,tangent u v→ read A v u=0
def freeTrace (A:Mat):Mat:=A-(A.trace/6) • (1:Mat)
lemma dot_axis_l (i:Axis) (u:Vec):dot (axis i) u=u i:=by simp [dot,axis,Pi.single_apply,ite_mul]
lemma dot_axis_r (u:Vec) (i:Axis):dot u (axis i)=u i:=by simp [dot,axis,Pi.single_apply,mul_ite]
lemma dot_sym (u v:Vec):dot u v=dot v u:=by unfold dot;simp_rw [mul_comm]
lemma dot_left (a b:ℝ) (x y z:Vec):dot (a • x+b • y) z=a*dot x z+b*dot y z:=by
  unfold dot;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum];simp_rw [mul_assoc]
lemma dot_right (a b:ℝ) (x y z:Vec):dot z (a • x+b • y)=a*dot z x+b*dot z y:=by
  rw [dot_sym,dot_left,dot_sym x,dot_sym y]
lemma read_axis (A:Mat) (i j:Axis):read A (axis i) (axis j)=A i j:=by
  rw [read,dot_axis_l];simp [axis,Matrix.mulVec_single]
lemma read_left (A:Mat) (a b:ℝ) (x y z:Vec):read A (a • x+b • y) z=a*read A x z+b*read A y z:=dot_left ..
lemma read_right (A:Mat) (a b:ℝ) (x y z:Vec):read A z (a • x+b • y)=a*read A z x+b*read A z y:=by
  unfold read;rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,dot_right]
lemma vacuum_trace (A:Mat):freeTrace A=0 ↔ A=(A.trace/6) • (1:Mat):=sub_eq_zero
theorem all_angular_iff (A:Mat):angularZero A ↔ freeTrace A=0:=by
  rw [vacuum_trace];constructor
  · intro H
    have off (i j:Axis) (h:i≠j):A i j=0:=by
      have a:isSphere (axis j):=by rw [isSphere,dot_axis_l];simp [axis]
      have b:tangent (axis j) (axis i):=by rw [tangent,dot_axis_l];simp [axis,Pi.single_apply,h,Ne.symm h]
      simpa only [read_axis] using H (axis j) a (axis i) b
    have diag (i j:Axis):A i i=A j j:=by
      by_cases h:i=j
      · subst i;rfl
      let u:Vec:=(3/5:ℝ) • axis i+(4/5:ℝ) • axis j
      let v:Vec:=(4/5:ℝ) • axis i+(-3/5:ℝ) • axis j
      have a:isSphere u:=by unfold isSphere u;rw [dot_left,dot_right,dot_right];simp only [dot_axis_l];norm_num [axis,Pi.single_apply,h,Ne.symm h]
      have b:tangent u v:=by unfold tangent u v;rw [dot_left,dot_right,dot_right];simp only [dot_axis_l];norm_num [axis,Pi.single_apply,h,Ne.symm h]
      have E:=H u a v b;unfold u v at E;rw [read_left,read_right,read_right,read_axis,read_axis,read_axis,read_axis,off i j h,off j i (Ne.symm h)] at E
      linarith
    ext i j
    by_cases q:i=j
    · subst j
      have E:A.trace=6*A i i:=by change (∑ j,A j j)=_;simp_rw [diag _ i];simp
      simp [E]
    · simp [Matrix.one_apply,q,off i j q]
  · intro H u hu v hv
    rw [H,read,Matrix.smul_mulVec,Matrix.one_mulVec]
    change (∑ i,v i*((A.trace/6)*u i))=0
    rw [show (∑ i,v i*((A.trace/6)*u i))=(A.trace/6)*dot v u by unfold dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring,
      dot_sym v u,hv,mul_zero]
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.all_angular_iff
