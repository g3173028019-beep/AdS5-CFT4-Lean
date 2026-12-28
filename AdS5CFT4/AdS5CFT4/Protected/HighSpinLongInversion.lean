import AdS5CFT4.Protected.HighSpinLongGeometry

/-! Inversion is the actual orthogonal reflection in the real
Euclidean separation vector. Its derivatives obey the precise
contractions entering the first Thomas divergence. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Long
open Finset Complex
open scoped BigOperators
lemma dot_sub(v w r:Vec):dot v (fun i=>w i-r i)=dot v w-dot v r:=by simp only [dot,mul_sub,sum_sub_distrib]
lemma dot_scale(v w:Vec)(c:ℂ):dot v (fun i=>c*w i)=c*dot v w:=by
  unfold dot;simp_rw [show ∀i:Fin 4,v i*(c*w i)=c*(v i*w i) from fun i=>by ring,←mul_sum]
lemma dot_add(v w r:Vec):dot v (fun i=>w i+r i)=dot v w+dot v r:=by simp only [dot,mul_add,sum_add_distrib]
lemma inv_read(x:R4)(w:Vec):inv x w=fun i=>w i-(2*b x w/Q x)*cx x i:=by ext i;unfold inv;ring
lemma dot_z_inv(x:R4)(z w:Vec):dot z (inv x w)=H x z w:=by
  rw [inv_read,dot_sub,dot_scale,dot_comm z (cx x)]
  unfold H b;ring
lemma dot_x_inv(x:R4)(hQ:Q x≠0)(w:Vec):dot (cx x) (inv x w)=-b x w:=by
  rw [inv_read,dot_sub,dot_scale,q_dot];unfold b;field_simp [hQ];ring
lemma dot_w_inv(x:R4)(w:Vec)(hw:dot w w=0):dot w (inv x w)=-2*b x w^2/Q x:=by
  rw [inv_read,dot_sub,dot_scale,hw,dot_comm w (cx x)];unfold b;ring
lemma inv_norm(x:R4)(hQ:Q x≠0)(w:Vec):dot (inv x w) (inv x w)=dot w w:=by
  calc _=dot (inv x w) (fun i=>w i-(2*b x w/Q x)*cx x i):=congrArg (dot (inv x w)) (inv_read x w)
       _=dot w (inv x w)-(2*b x w/Q x)*dot (cx x) (inv x w):=by rw [dot_sub,dot_scale,dot_comm (inv x w) w,dot_comm (inv x w) (cx x)]
       _=dot w w:=by rw [dot_x_inv x hQ,inv_read x w,dot_sub,dot_scale,dot_comm w (cx x)];unfold b;ring
lemma inv_sym(x:R4)(z w:Vec):dot z (inv x w)=dot w (inv x z):=by rw [dot_z_inv,dot_z_inv];unfold H;rw [dot_comm z w];ring
lemma inv_div(x:R4)(hQ:Q x≠0)(w:Vec):(∑i:Fin 4,dInv x w i i)=-6*b x w/Q x:=by
  have E(i:Fin 4):dInv x w i i=(-2/Q x)*(cx x i*w i)+(-2*b x w/Q x)+(4*b x w/Q x^2)*(cx x i*cx x i):=by
    unfold dInv de;simp;ring
  simp_rw [E,sum_add_distrib,←mul_sum]
  rw [show (∑i:Fin 4,cx x i*w i)=b x w from rfl,show (∑i:Fin 4,cx x i*cx x i)=dot (cx x) (cx x) from rfl,q_dot]
  simp [Fintype.card_fin] <;>field_simp [hQ] <;>ring
lemma H_inv_dot(x:R4)(hQ:Q x≠0)(z w:Vec)(hw:dot w w=0):
    (∑i:Fin 4,dH x z w i*inv x w i)=-2*b x w*H x z w/Q x:=by
  have E(i:Fin 4):dH x z w i*inv x w i=
    (-2*b x w/Q x)*(z i*inv x w i)+(-2*b x z/Q x)*(w i*inv x w i)+
      (4*b x z*b x w/Q x^2)*(cx x i*inv x w i):=by unfold dH;ring
  simp_rw [E,sum_add_distrib,←mul_sum]
  change (-2*b x w/Q x)*dot z (inv x w)+(-2*b x z/Q x)*dot w (inv x w)+
      (4*b x z*b x w/Q x^2)*dot (cx x) (inv x w)=_
  rw [dot_z_inv,dot_w_inv x w hw,dot_x_inv x hQ]
  ring
lemma H_axis_jet_zero(x:R4)(z w:Vec)(hz:b x z=0)(hw:b x w=0)(a:Fin 4):dH x z w a=0:=by simp [dH,hz,hw]
lemma H_axis_read(x:R4)(z w:Vec)(hz:b x z=0)(hw:b x w=0):H x z w=dot z w:=by simp [H,hz,hw]
lemma inv_axis_read(x:R4)(w:Vec)(hw:b x w=0):inv x w=w:=by ext i;simp [inv,hw]
lemma weight_succ(x:R4)(h:0<qR x)(a:ℝ):weight x (a+1)=weight x a/Q x:=by
  unfold weight Q
  rw [show -(a+1)=-a+(-1) by ring,Real.rpow_add h,Real.rpow_neg_one]
  push_cast;ring
#print axioms inv_norm
#print axioms inv_div
#print axioms H_inv_dot
end AdS5CFT4.Protected.HighSpin.Long
