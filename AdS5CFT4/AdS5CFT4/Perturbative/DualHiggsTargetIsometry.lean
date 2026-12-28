import AdS5CFT4.Perturbative.DualHiggsWard

/-! Independent dual Euclidean AdS5 Poincaré tangent metric at positive
radial coordinate m, as in 0908.0684 §2. The actual gauge Higgs-region
inversion on (x,m) is identical to the target isometry; prove its true
directional differential and preservation of each two-dimensional local
worldsheet area determinant. This does not impose a worldsheet saddle
or a quantum string-to-gauge amplitude equality. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual.Higgs
open Real Filter
open scoped RealInnerProductSpace Topology
set_option backward.isDefEq.respectTransparency false

def dot(a b:Region):ℝ:=inner ℝ a.1 b.1+a.2*b.2
def tangent(a u:Region):Region:=
  ((radius a)⁻¹•u.1-(2*dot a u/radius a^2)•a.1,
    u.2/radius a-2*dot a u*a.2/radius a^2)
def path(a u:Region)(t:ℝ):Region:=(a.1+t•u.1,a.2+t*u.2)

theorem path_radius(a u:Region)(t:ℝ):
    radius (path a u t)=radius a+2*t*dot a u+t^2*radius u:=by
  unfold path radius dot
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
  ring

theorem radius_derivative(a u:Region):
    HasDerivAt (fun t:ℝ=>radius (path a u t)) (2*dot a u) 0:=by
  have E:=(((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (dot a u)).const_add (radius a)
  have Q:=((hasDerivAt_id (0:ℝ)).pow 2).mul_const (radius u)
  convert E.add Q using 1
  · funext t
    exact path_radius a u t
  · simp

theorem actual_radial_tangent(a u:Region)(M:a.2≠0):
    HasDerivAt (fun t:ℝ=>(inv5 (path a u t)).2) (tangent a u).2 0:=by
  have D:HasDerivAt (fun t:ℝ=>a.2+t*u.2) u.2 0:=by
    convert ((hasDerivAt_id (0:ℝ)).mul_const u.2).const_add a.2 using 1
    · funext t; rfl
    · ring
  have N:radius (path a u 0)≠0:=by
    rw [path_radius];simp [radius_pos a M |>.ne']
  have E:=D.div (radius_derivative a u) N
  convert E using 1
  · funext t;rfl
  · rw [path_radius]
    simp [tangent]
    field_simp [(radius_pos a M).ne'] <;>ring

set_option synthInstance.maxHeartbeats 80000 in
theorem actual_position_tangent(a u:Region)(M:a.2≠0):
    HasDerivAt (fun t:ℝ=>(inv5 (path a u t)).1) (tangent a u).1 0:=by
  have D:HasDerivAt (fun t:ℝ=>a.1+t•u.1) u.1 0:=by
    convert (hasDerivAt_const (0:ℝ) a.1).add ((hasDerivAt_id (0:ℝ)).smul_const u.1) using 1
    · funext t; rfl
    · simp
  have N:radius (path a u 0)≠0:=by
    rw [path_radius];simp [radius_pos a M |>.ne']
  have E:=((radius_derivative a u).inv N).smul D
  convert E using 1
  · funext t;rfl
  · rw [path_radius]
    simp [tangent,sub_eq_add_neg,neg_div,neg_smul,Pi.inv_apply]
    all_goals first | rfl | (congr 1 <;> simp [path_radius])

theorem tangent_inner(a u v:Region)(M:a.2≠0):
    dot (tangent a u) (tangent a v)=dot u v/(radius a)^2:=by
  have A:=radius_pos a M
  unfold tangent dot
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm u.1 a.1,real_inner_self_eq_norm_sq]
  field_simp [A.ne']
  unfold radius
  ring

def metric(a u v:Region):ℝ:=dot u v/a.2^2

theorem true_target_isometry(a u v:Region)(M:a.2≠0):
    metric (inv5 a) (tangent a u) (tangent a v)=metric a u v:=by
  unfold metric
  rw [tangent_inner a u v M]
  unfold inv5
  field_simp [radius_pos a M |>.ne',M]

def areaGram(a u v:Region):ℝ:=metric a u u*metric a v v-(metric a u v)^2

theorem true_local_area(a u v:Region)(M:a.2≠0):
    sqrt (areaGram (inv5 a) (tangent a u) (tangent a v))=sqrt (areaGram a u v):=by
  unfold areaGram
  rw [true_target_isometry a u u M,true_target_isometry a v v M,true_target_isometry a u v M]

#print axioms actual_radial_tangent
#print axioms actual_position_tangent
#print axioms true_target_isometry
#print axioms true_local_area
end AdS5CFT4.Perturbative.Dual.Higgs
