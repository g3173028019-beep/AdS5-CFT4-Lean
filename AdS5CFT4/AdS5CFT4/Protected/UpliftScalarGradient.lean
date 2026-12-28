import AdS5CFT4.Protected.UpliftSphereProjection
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Real sphere paths and the same nonlinear scalar-potential tensor
U=2µᵀT²µ−∆TrT is the angular dependence of the electric five-form.
Both its genuine angular directional derivative and the multiplicative
variation of the original 5d scalar potential use 2T²−T TrT. -/
noncomputable section
namespace AdS5CFT4.Protected.Uplift
open BigOperators Matrix
def arc (u v:Vec) (t:ℝ):Vec:=fun i=>(u i+t*v i)/Real.sqrt (1+t^2*dot v v)
lemma dot_pos (v:Vec):0≤dot v v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
lemma arc_unit {u v:Vec} (hu:isSphere u) (hv:tangent u v) (t:ℝ):isSphere (arc u v t):=by
  have R:0<1+t^2*dot v v:=by positivity [dot_pos v]
  let d:=Real.sqrt (1+t^2*dot v v)
  have D:0<d:=Real.sqrt_pos.mpr R
  have E:arc u v t=d⁻¹ • u+(t/d) • v:=by ext i;unfold arc d;dsimp;ring
  rw [isSphere,E,dot_left,dot_right,dot_right,hu,hv,dot_sym v u,hv]
  have S:d^2=1+t^2*dot v v:=Real.sq_sqrt R.le
  field_simp [D.ne'];linear_combination -S
lemma arc_zero (u v:Vec):arc u v 0=u:=by ext i;simp [arc]
lemma arc_velocity (u v:Vec) (i:Axis):HasDerivAt (fun t=>arc u v t i) (v i) 0:=by
  have C:=(((hasDerivAt_pow 2 (0:ℝ)).mul_const (dot v v)).const_add 1)
  have S:HasDerivAt (fun t:ℝ=>Real.sqrt (1+t^2*dot v v)) 0 0:=by
    simpa using C.sqrt (by norm_num)
  have L:HasDerivAt (fun t:ℝ=>u i+t*v i) (v i) 0:=by convert ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (u i) using 1 <;> simp
  simpa [arc] using L.fun_div S (by norm_num)
def shapeTensor (T:Mat):Mat:=(2:ℝ) • (T*T)-T.trace • T
def delta (T:Mat) (u:Vec):=read T u u
def U (T:Mat) (u:Vec):=2*read (T*T) u u-delta T u*T.trace
lemma read_expand (A:Mat) (v u:Vec):read A v u=∑ i,∑ j,v i*A i j*u j:=by
  unfold read dot Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
lemma read_matrix (a b:ℝ) (A B:Mat) (v u:Vec):
    read (a • A+b • B) v u=a*read A v u+b*read B v u:=by
  simp only [read_expand,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring
lemma U_as_form (T:Mat) (u:Vec):U T u=read (shapeTensor T) u u:=by
  have E:shapeTensor T=(2:ℝ) • (T*T)+(-T.trace) • T:=by unfold shapeTensor;rw [neg_smul,sub_eq_add_neg]
  rw [E,read_matrix,U,delta];ring
lemma read_symm {A:Mat} (h:A.IsSymm) (v u:Vec):read A v u=read A u v:=by
  rw [read_expand,read_expand,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;rw [h.apply j i];ring
lemma shape_symm {T:Mat} (h:T.IsSymm):(shapeTensor T).IsSymm:=by
  unfold Matrix.IsSymm at h ⊢;simp [shapeTensor,transpose_mul,h]
lemma read_curve (A:Mat) (u v:ℝ→Vec) (du dv:Vec) (r:ℝ)
    (hu:∀ i,HasDerivAt (fun s=>u s i) (du i) r) (hv:∀ i,HasDerivAt (fun s=>v s i) (dv i) r):
    HasDerivAt (fun s=>read A (v s) (u s)) (read A dv (u r)+read A (v r) du) r:=by
  simp_rw [read_expand];rw [←Finset.sum_add_distrib];simp_rw [←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _=>HasDerivAt.fun_sum (fun j _=>((hv i).mul_const (A i j)).mul (hu j)))
theorem angular_gradient {T:Mat} (h:T.IsSymm) (u v:Vec):
    HasDerivAt (fun s=>U T (arc u v s)) (2*read (shapeTensor T) v u) 0:=by
  have P:=read_curve (shapeTensor T) (arc u v) (arc u v) v v 0 (arc_velocity u v) (arc_velocity u v)
  simp only [arc_zero] at P;rw [read_symm (shape_symm h) u v,←two_mul] at P;simpa only [U_as_form] using P
def potential (T:Mat):ℝ:=(T*T).trace-T.trace^2/2
theorem potential_gradient (T H:Mat):
    HasDerivAt (fun t:ℝ=>potential (T+t • (T*H))) ((shapeTensor T*H).trace) 0:=by
  let D:=T*H
  have E (t:ℝ):potential (T+t • D) =potential T+
    t*(2*(T*D).trace-T.trace*D.trace)+t^2*((D*D).trace-D.trace^2/2):=by
    unfold potential
    simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,trace_add,trace_smul,smul_eq_mul,Matrix.trace_mul_comm D T];ring
  have g:(shapeTensor T*H).trace=2*(T*D).trace-T.trace*D.trace:=by
    unfold shapeTensor D;simp only [sub_mul,smul_mul_assoc,trace_sub,trace_smul,smul_eq_mul,Matrix.mul_assoc]
  change HasDerivAt (fun t:ℝ=>potential (T+t • D)) _ 0
  simp_rw [E];rw [g]
  convert (((hasDerivAt_id (0:ℝ)).mul_const (2*(T*D).trace-T.trace*D.trace)).const_add (potential T)).add
    ((hasDerivAt_pow 2 0).mul_const ((D*D).trace-D.trace^2/2)) using 1 <;> first | rfl | simp
end AdS5CFT4.Protected.Uplift
#print axioms AdS5CFT4.Protected.Uplift.angular_gradient
#print axioms AdS5CFT4.Protected.Uplift.potential_gradient
