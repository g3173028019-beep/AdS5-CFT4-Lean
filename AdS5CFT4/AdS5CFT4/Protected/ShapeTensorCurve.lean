import AdS5CFT4.Protected.ShapeTensorFrame
/-! Great-circle geodesics and tangent parallel transport in the
actual real ambient sphere. The component contraction is proved
directly in this embedding, including the nontrivial constant
part of the transported skew covector. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor
open Finset Real
open scoped BigOperators
lemma pair_addV(z:C)(x y:V):pair z (x+y)=pair z x+pair z y:=by
 unfold pair;push_cast;simp [Pi.add_apply,mul_add,sum_add_distrib]
lemma pair_subV(z:C)(x y:V):pair z (x-y)=pair z x-pair z y:=by
 unfold pair;push_cast;simp [Pi.sub_apply,mul_sub,sum_sub_distrib]
lemma pair_scaleV(z:C)(a:ℝ)(x:V):pair z (a • x)=(a:ℂ)*pair z x:=by
 unfold pair;push_cast;simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
 rw [mul_sum];apply sum_congr rfl;intro i _;ring
lemma realDot_comm(x y:V):realDot x y=realDot y x:=by unfold realDot;simp_rw [mul_comm]
lemma dot_add(x y z:V):realDot x (y+z)=realDot x y+realDot x z:=by unfold realDot;simp [Pi.add_apply,mul_add,sum_add_distrib]
lemma dot_sub(x y z:V):realDot x (y-z)=realDot x y-realDot x z:=by unfold realDot;simp [Pi.sub_apply,mul_sub,sum_sub_distrib]
lemma dot_scale(x y:V)(r:ℝ):realDot x (r • y)=r*realDot x y:=by unfold realDot;simp [Pi.smul_apply,smul_eq_mul];rw [mul_sum];apply sum_congr rfl;intro _ _;ring
lemma dot_addL(x y z:V):realDot (x+y) z=realDot x z+realDot y z:=by rw [realDot_comm _ z,dot_add,realDot_comm z x,realDot_comm z y]
lemma dot_scaleL(x y:V)(r:ℝ):realDot (r • x) y=r*realDot x y:=by rw [realDot_comm _ y,dot_scale,realDot_comm y x]
def curve(x e:V)(t:ℝ):V:=cos t • x+sin t • e
def vel(x e:V)(t:ℝ):V:=(-sin t) • x+cos t • e
def parallel(x e a:V)(t:ℝ):V:=
 a+((cos t-1)*realDot a e) • e-(sin t*realDot a e) • x
theorem curve_derivative(x e:V)(t:ℝ)(j:A):HasDerivAt (fun r=>curve x e r j) (vel x e t j) t:=by
 change HasDerivAt (fun r=>cos r*x j+sin r*e j) (-sin t*x j+cos t*e j) t
 exact ((hasDerivAt_cos t).mul_const (x j)).add ((hasDerivAt_sin t).mul_const (e j))
theorem curve_second(x e:V)(t:ℝ)(j:A):HasDerivAt (fun r=>vel x e r j) (-curve x e t j) t:=by
 change HasDerivAt (fun r=>-sin r*x j+cos r*e j) (-(cos t*x j+sin t*e j)) t
 convert (((hasDerivAt_sin t).neg.mul_const (x j)).add ((hasDerivAt_cos t).mul_const (e j))) using 1 <;> ring
theorem normal_curve(x e:V)(hx:realDot x x=1)(he:realDot e e=1)(hxe:realDot x e=0)(t:ℝ):
 realDot (curve x e t) (curve x e t)=1:=by
 unfold curve
 simp [dot_add,dot_scale,dot_addL,dot_scaleL,hx,he,hxe,show realDot e x=0 by rw [realDot_comm,hxe]]
 nlinarith [sin_sq_add_cos_sq t]
theorem parallel_tangent(x e a:V)(hx:realDot x x=1)(he:realDot e e=1)(hxe:realDot x e=0)(ha:realDot x a=0)(t:ℝ):
 realDot (curve x e t) (parallel x e a t)=0:=by
 unfold curve parallel
 simp [dot_add,dot_scale,dot_sub,dot_addL,dot_scaleL,hx,he,hxe,ha,show realDot e x=0 by rw [realDot_comm,hxe],realDot_comm e a]
 ring
theorem parallel_normal_derivative(x e a:V)(t:ℝ)(j:A):
 HasDerivAt (fun r=>parallel x e a r j) (-realDot a e*curve x e t j) t:=by
 change HasDerivAt (fun r=>a j+(cos r-1)*realDot a e*e j-sin r*realDot a e*x j)
   (-realDot a e*(cos t*x j+sin t*e j)) t
 have H:=((hasDerivAt_const t (a j)).add ((((hasDerivAt_cos t).sub_const 1).mul_const (realDot a e)).mul_const (e j))).sub
   (((hasDerivAt_sin t).mul_const (realDot a e)).mul_const (x j))
 convert H using 1 <;>ring
lemma pair_curve(v:C)(x e:V)(t:ℝ):
 pair v (curve x e t)=(cos t:ℂ)*pair v x+(sin t:ℂ)*pair v e:=by rw [curve,pair_addV,pair_scaleV,pair_scaleV]
lemma pair_parallel(v:C)(x e a:V)(t:ℝ):
 pair v (parallel x e a t)=pair v a+((cos t:ℂ)-1)*(realDot a e:ℂ)*pair v e-(sin t:ℂ)*(realDot a e:ℂ)*pair v x:=by
 rw [parallel,pair_subV,pair_addV,pair_scaleV,pair_scaleV];push_cast;rfl
lemma Y_curve(x e:V)(t:ℝ):Y (curve x e t)=(cos t:ℂ)*Y x+(sin t:ℂ)*Y e:=pair_curve u x e t
lemma W_parallel_curve(x e a:V)(t:ℝ):
 W (curve x e t) (parallel x e a t)=
 (realDot a e:ℂ)*W x e+(cos t:ℂ)*(W x a-(realDot a e:ℂ)*W x e)+(sin t:ℂ)*W e a:=by
 simp_rw [W_read,Y,pair_curve,pair_parallel]
 have H:(sin t:ℂ)^2+(cos t:ℂ)^2=1:=by exact_mod_cast sin_sq_add_cos_sq t
 linear_combination ((realDot a e:ℂ)*(pair u x*pair v e-pair v x*pair u e))*H
end AdS5CFT4.Protected.ShapeTensor
#print axioms AdS5CFT4.Protected.ShapeTensor.curve_second
#print axioms AdS5CFT4.Protected.ShapeTensor.parallel_tangent
#print axioms AdS5CFT4.Protected.ShapeTensor.parallel_normal_derivative
#print axioms AdS5CFT4.Protected.ShapeTensor.W_parallel_curve
