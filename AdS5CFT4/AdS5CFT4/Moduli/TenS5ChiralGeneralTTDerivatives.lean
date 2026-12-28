import AdS5CFT4.Moduli.TenS5ChiralHermitianTensorGram
import AdS5CFT4.Moduli.TenS5ChiralTTBackreaction
noncomputable section
namespace AdS5CFT4.Moduli.ChiralGeneralTT
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB actual_unit_radial)
open AdS5CFT4.Moduli.ChiralHermitianHessian (rawS ambientS actual_ambientS actual_traceS alpha_first beta_first)
open AdS5CFT4.Moduli.ChiralTTBackreaction (actual_Ptrace)
open scoped BigOperators
lemma actual_y_r(A:AData)(y v:Vec)(t:ℝ)(i k:Axis):
 rA A (fun a=>y a+t*v a) i k=rA A y i k+t*rA A v i k ∧
 rB A (fun a=>y a+t*v a) i k=rB A y i k+t*rB A v i k:=by
 constructor
 · unfold rA;simp_rw [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
 · unfold rB;simp_rw [add_mul,mul_assoc,sum_add_distrib,←mul_sum]
lemma actual_axis_r(A:AData)(a i k:Axis):rA A (axis a) i k=alpha A a i k ∧ rB A (axis a) i k=beta A a i k:=by
 constructor
 · unfold rA axis delta;simp [ite_mul]
 · unfold rB axis delta;simp [ite_mul]
def bilinY(A:AData)(y v:Vec)(i j:Axis):ℝ:=∑k:Axis,(rA A y i k*rA A v j k+rB A y i k*rB A v j k)
def polarY(A:AData)(y v:Vec)(i j:Axis):ℝ:=bilinY A y v i j+bilinY A v y i j
def alongY(A:AData)(y v:Vec)(i j:Axis)(t:ℝ):ℝ:=rawS A (fun a=>y a+t*v a) i j
lemma actual_y_path(A:AData)(y v:Vec)(i j:Axis)(t:ℝ):alongY A y v i j t=rawS A y i j+t*polarY A y v i j+t^2*rawS A v i j:=by
 unfold alongY rawS polarY bilinY
 simp_rw [(actual_y_r A y v t _ _).1,(actual_y_r A y v t _ _).2]
 have E (k:Axis):(rA A y i k+t*rA A v i k)*(rA A y j k+t*rA A v j k)+(rB A y i k+t*rB A v i k)*(rB A y j k+t*rB A v j k)=
 (rA A y i k*rA A y j k+rB A y i k*rB A y j k)+t*(rA A y i k*rA A v j k+rB A y i k*rB A v j k)+t*(rA A v i k*rA A y j k+rB A v i k*rB A y j k)+t^2*(rA A v i k*rA A v j k+rB A v i k*rB A v j k):=by ring
 simp_rw [E,sum_add_distrib,←mul_sum]
 simp_rw [sum_add_distrib];ring
lemma actual_y_jet(A:AData)(y v:Vec)(i j:Axis)(t:ℝ):HasDerivAt (alongY A y v i j) (polarY A y v i j+2*t*rawS A v i j) t:=by
 have H:=((((hasDerivAt_id' t).mul_const (polarY A y v i j)).const_add (rawS A y i j)).add ((hasDerivAt_pow 2 t).mul_const (rawS A v i j)))
 convert H using 1
 · funext s;rw [actual_y_path];simp <;>ring
 · simp <;>ring
lemma actual_y_second(A:AData)(y v:Vec)(i j:Axis)(t:ℝ):deriv (fun s=>deriv (alongY A y v i j) s) t=2*rawS A v i j:=by
 have E:(fun s=>deriv (alongY A y v i j) s)=fun s:ℝ=>2*s*rawS A v i j+polarY A y v i j:=by funext s;rw [(actual_y_jet A y v i j s).deriv];ring
 rw [E]
 have H:=((((hasDerivAt_id' t).const_mul 2).mul_const (rawS A v i j)).const_add (polarY A y v i j)).deriv
 convert H using 1 <;>simp
/-- Antisymmetric ambient radial contraction is tangent. -/
lemma actual_radial_tangent(A:AData)(y:Vec)(k:Axis):(∑i:Axis,y i*rA A y i k)=0 ∧ (∑i:Axis,y i*rB A y i k)=0:=by
 constructor
 · unfold rA;simp_rw [mul_sum]
   let f (i a:Axis):ℝ:=y i*(y a*alpha A a i k)
   have H:(∑i:Axis,∑a:Axis,f i a)=(∑i:Axis,∑a:Axis,f a i):=sum_comm
   have E:(∑i:Axis,∑a:Axis,f a i)= -(∑i:Axis,∑a:Axis,f i a):=by
    rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;rw [←sum_neg_distrib];apply sum_congr rfl;intro a _
    unfold f;rw [alpha_first A a i k];ring
   rw [E] at H;change (∑i:Axis,∑a:Axis,f i a)=0;linear_combination H/2
 · unfold rB;simp_rw [mul_sum]
   let f (i a:Axis):ℝ:=y i*(y a*beta A a i k)
   have H:(∑i:Axis,∑a:Axis,f i a)=(∑i:Axis,∑a:Axis,f a i):=sum_comm
   have E:(∑i:Axis,∑a:Axis,f a i)= -(∑i:Axis,∑a:Axis,f i a):=by
    rw [←sum_neg_distrib];apply sum_congr rfl;intro i _;rw [←sum_neg_distrib];apply sum_congr rfl;intro a _
    unfold f;rw [beta_first A a i k];ring
   rw [E] at H;change (∑i:Axis,∑a:Axis,f i a)=0;linear_combination H/2
lemma actual_S_tangent(A:AData)(y:Vec)(j:Axis):(∑i:Axis,y i*rawS A y i j)=0:=by
 unfold rawS;simp_rw [mul_sum];rw [sum_comm]
 apply sum_eq_zero;intro k _
 simp_rw [mul_add,sum_add_distrib,←mul_assoc,←sum_mul]
 rw [(actual_radial_tangent A y k).1,(actual_radial_tangent A y k).2];ring
lemma actual_S_symm(A:AData)(y:Vec)(i j:Axis):rawS A y i j=rawS A y j i:=by unfold rawS;apply sum_congr rfl;intro k _;ring
lemma actual_S_axis_sum(A:AData)(i j:Axis):(∑a:Axis,rawS A (axis a) i j)=ambientS A i j:=by
 unfold rawS ambientS;simp_rw [(actual_axis_r A _ _ _).1,(actual_axis_r A _ _ _).2]
#print axioms actual_y_jet
#print axioms actual_y_second
#print axioms actual_radial_tangent
#print axioms actual_S_axis_sum
end AdS5CFT4.Moduli.ChiralGeneralTT
