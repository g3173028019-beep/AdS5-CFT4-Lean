import AdS5CFT4.Moduli.TenS5ChiralGeneralTTDerivatives
import AdS5CFT4.Moduli.TenS5ChiralTTBackreaction
noncomputable section
namespace AdS5CFT4.Moduli.ChiralGeneralTT
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianScalarSource (rA rB actual_unit_radial)
open AdS5CFT4.Moduli.ChiralHermitianHessian (rawS ambientS actual_ambientS actual_traceS alpha_first beta_first)
open AdS5CFT4.Moduli.ChiralTTBackreaction (actual_Ptrace)
open scoped BigOperators
def divTerm(A:AData)(y:Vec)(j l a k:Axis):ℝ:=y l*(alpha A a l k*alpha A a j k+beta A a l k*beta A a j k)
lemma actual_polar_axis(A:AData)(y:Vec)(a j:Axis):polarY A y (axis a) a j= -(∑k:Axis,∑l:Axis,divTerm A y j l a k):=by
 unfold polarY bilinY
 simp_rw [(actual_axis_r A _ _ _).1,(actual_axis_r A _ _ _).2]
 have Z (k:Axis):alpha A a a k=0:=by linarith [alpha_first A a a k]
 have W (k:Axis):beta A a a k=0:=by linarith [beta_first A a a k]
 simp_rw [Z,W,zero_mul,add_zero];simp only [Finset.sum_const_zero,add_zero]
 rw [←sum_neg_distrib];apply sum_congr rfl;intro k _
 unfold rA rB divTerm;simp_rw [sum_mul,←sum_add_distrib];rw [←sum_neg_distrib]
 apply sum_congr rfl;intro l _;rw [alpha_first A a l k,beta_first A a l k];ring
def ambientDiv(A:AData)(y:Vec)(j:Axis):ℝ:=∑a:Axis,deriv (alongY A y (axis a) a j) 0
theorem actual_ambientDiv(A:AData)(y:Vec)(j:Axis):ambientDiv A y j= -2*mag2 A*y j:=by
 unfold ambientDiv;simp_rw [(actual_y_jet A y _ _ _ 0).deriv,mul_zero,zero_mul,add_zero]
 calc _= -(∑a:Axis,∑k:Axis,∑l:Axis,divTerm A y j l a k):=by simp_rw [actual_polar_axis,sum_neg_distrib]
      _= -(∑l:Axis,∑a:Axis,∑k:Axis,divTerm A y j l a k):=by
        have H:(∑a:Axis,∑k:Axis,∑l:Axis,divTerm A y j l a k)=∑l:Axis,∑a:Axis,∑k:Axis,divTerm A y j l a k:=by
          calc _=∑a:Axis,∑l:Axis,∑k:Axis,divTerm A y j l a k:=by apply sum_congr rfl;intro a _;exact sum_comm
               _=_:=sum_comm
        exact congrArg (fun z:ℝ=> -z) H
      _= -(∑l:Axis,y l*ambientS A l j):=by unfold divTerm ambientS;simp_rw [mul_sum]
      _=_:=by
        have E:(∑l:Axis,y l*ambientS A l j)=2*mag2 A*y j:=by
          rw [sum_eq_single j]
          · rw [actual_ambientS];simp [delta] <;>ring
          · intro l _ h;rw [actual_ambientS];simp [delta,h]
          · simp
        rw [E];ring
def ambientLap(A:AData)(y:Vec)(i j:Axis):ℝ:=∑a:Axis,deriv (fun t=>deriv (alongY A y (axis a) i j) t) 0
lemma actual_ambientLap(A:AData)(y:Vec)(i j:Axis):ambientLap A y i j=4*mag2 A*delta i j:=by
 unfold ambientLap;simp_rw [actual_y_second,←mul_sum];rw [actual_S_axis_sum,actual_ambientS];ring
lemma actual_y_Euler(A:AData)(y:Vec)(i j:Axis):polarY A y y i j=2*rawS A y i j:=by unfold polarY bilinY rawS;ring
def HT(A:AData)(y:Vec)(i j:Axis):ℝ:=rawS A y i j-2*mag2 A/5*P y i j
lemma actual_HTtrace(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1):(∑i:Axis,HT A y i i)=0:=by
 unfold HT;simp_rw [sum_sub_distrib,←mul_sum];rw [actual_traceS,actual_unit_radial A y hy,actual_Ptrace y hy];ring
lemma actual_HTtangent(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(j:Axis):(∑i:Axis,y i*HT A y i j)=0:=by
 have E (i:Axis):y i*HT A y i j=y i*rawS A y i j-2*mag2 A/5*(y i*P y i j):=by unfold HT;ring
 simp_rw [E,sum_sub_distrib,←mul_sum,actual_S_tangent,actual_normal_projection y hy j];ring
lemma actual_projected_div(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(j:Axis):(∑k:Axis,P y j k*ambientDiv A y k)=0:=by
 have E:(∑k:Axis,P y j k*y k)=0:=by
  calc _=∑k:Axis,y k*P y k j:=by
        apply sum_congr rfl;intro k _
        have H:delta j k=delta k j:=by simp [delta,eq_comm]
        unfold P;rw [H];ring
       _=_:=actual_normal_projection y hy j
 simp_rw [actual_ambientDiv]
 have F (k:Axis):P y j k*(-2*mag2 A*y k)=(-2*mag2 A)*(P y j k*y k):=by ring
 simp_rw [F,←mul_sum,E];ring
/-- Standard round induced connection formula: for homogeneous
quadratic tangent S, ∇div is projected ambient div (actual Euler
and tangency above); rough Lap is 4|α|² P−10S, ∇P=0. Thus true
arbitrary Hermitian source is scalar trace + TT rank-two k=2. -/
lemma actual_rough_read(A:AData)(y:Vec)(i j:Axis):4*mag2 A*P y i j-10*rawS A y i j= -10*HT A y i j:=by unfold HT;ring
#print axioms actual_y_jet
#print axioms actual_y_second
#print axioms actual_radial_tangent
#print axioms actual_ambientDiv
#print axioms actual_ambientLap
#print axioms actual_HTtrace
#print axioms actual_HTtangent
#print axioms actual_projected_div
#print axioms actual_rough_read
end AdS5CFT4.Moduli.ChiralGeneralTT
