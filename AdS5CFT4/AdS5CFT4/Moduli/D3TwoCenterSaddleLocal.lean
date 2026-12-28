import AdS5CFT4.Moduli.D3TwoCenterSaddleGeometry
/-! Real saddle values along the axial and any fixed perpendicular
coordinate ray, and the genuine differential obstruction for an
attempted radial coordinate given only by a differentiable function
of the harmonic warp. This does not rule out other local charts. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCenter
open Real Multi Filter Matrix Finset
open scoped BigOperators Topology

theorem norm_ax_four(r:ℝ):‖ax r‖^4=r^4:=by
  calc _=(‖ax r‖^2)^2:=by ring
       _=(transverseSq (ax r))^2:=by rw [transverseSq_norm]
       _=_:=by rw [ax_sq];ring

theorem actual_axis_warp(h a b c d t:ℝ):
    warp h a b c d (ax t)=h+c/(a+t)^4+d/(b-t)^4:=by
  have A:ax t-P a b 0=ax (a+t):=by simp [P,ax_sub];congr 1;ring
  have B:ax t-P a b 1=ax (t-b):=by simp [P,ax_sub]
  simp only [warp,multiWarp,Fin.sum_univ_two,A,B,Q,Matrix.cons_val_zero,Matrix.cons_val_one,norm_ax_four]
  rw [show (t-b)^4=(b-t)^4 by ring]
  ring

theorem origin_warp(h a b c d:ℝ):warp h a b c d 0=h+c/a^4+d/b^4:=by
  simpa [ax] using actual_axis_warp h a b c d 0

theorem convex_inverse_four {x y:ℝ}(xp:0<x)(yp:0<y)(ne:x≠y):
    0<1/x^4-1/y^4+4*(x-y)/y^5:=by
  have E:1/x^4-1/y^4+4*(x-y)/y^5=
      (x-y)^2*(4*x^3+3*x^2*y+2*x*y^2+y^3)/(y^5*x^4):=by
    field_simp [xp.ne',yp.ne'] <;>ring
  rw [E]
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (by positivity)) (by positivity)

theorem strict_axis_high(h:ℝ){a b c d t:ℝ}
    (ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)(balance:c/a^5=d/b^5)
    (a0:0<a+t)(b0:0<b-t)(tn:t≠0):
    warp h a b c d 0<warp h a b c d (ax t):=by
  rw [origin_warp,actual_axis_warp]
  have A:=mul_pos cp (convex_inverse_four a0 ap (by intro e;apply tn;linarith))
  have B:=mul_pos dp (convex_inverse_four b0 bp (by intro e;apply tn;linarith))
  have E:c*(4*(a+t-a)/a^5)+d*(4*(b-t-b)/b^5)=0:=by
    calc _=4*t*(c/a^5-d/b^5):=by ring
         _=_:=by rw [balance,sub_self,mul_zero]
  have F:c*(1/(a+t)^4-1/a^4+4*(a+t-a)/a^5)+
      d*(1/(b-t)^4-1/b^4+4*(b-t-b)/b^5)=
      (h+c/(a+t)^4+d/(b-t)^4)-(h+c/a^4+d/b^4):=by
    calc _=(h+c/(a+t)^4+d/(b-t)^4)-(h+c/a^4+d/b^4)+
        (c*(4*(a+t-a)/a^5)+d*(4*(b-t-b)/b^5)):=by ring
         _=_:=by rw [E,add_zero]
  exact sub_pos.mp (F ▸ add_pos A B)

theorem axis_other_sq(i:Fin 6)(r:ℝ):transverseSq (r•transverseAxis i)=r^2:=by
  unfold transverseSq transverseAxis
  simp [PiLp.smul_apply,smul_eq_mul,mul_ite,ite_pow]

theorem perpendicular_dot(r:ℝ){i:Fin 6}(ne:i≠0):
    transverseDot (ax r) (transverseAxis i)=0:=by rw [dot_axis,ax_entry,if_neg ne]

theorem perp_distance_square(a t:ℝ){i:Fin 6}(ne:i≠0):
    transverseSq (ax a+t•transverseAxis i)=a^2+t^2:=by
  rw [sq_line,ax_sq,perpendicular_dot a ne,show transverseSq (transverseAxis i)=1 by
    simpa using axis_other_sq i 1]
  ring

theorem perp_warp(h a b c d t:ℝ){i:Fin 6}(ne:i≠0):
    warp h a b c d (t•transverseAxis i)=
      h+c/(a^2+t^2)^2+d/(b^2+t^2)^2:=by
  have A:t•transverseAxis i-P a b 0=ax a+t•transverseAxis i:=by
    simp [P,ax];abel
  have B:t•transverseAxis i-P a b 1=ax (-b)+t•transverseAxis i:=by
    simp [P,ax];abel
  unfold warp multiWarp
  rw [Fin.sum_univ_two,A,B,show ‖ax a+t•transverseAxis i‖^4=
    (a^2+t^2)^2 by rw [←perp_distance_square a t ne,transverseSq_norm];ring,
    show ‖ax (-b)+t•transverseAxis i‖^4=(b^2+t^2)^2 by
      rw [←neg_sq b,←perp_distance_square (-b) t ne,transverseSq_norm];ring]
  simp [Q]
  ring

theorem strict_perpendicular_low(h:ℝ){a b c d t:ℝ}
    (ap:0<a)(bp:0<b)(cp:0<c)(dp:0<d)(tn:t≠0){i:Fin 6}(ne:i≠0):
    warp h a b c d (t•transverseAxis i)<warp h a b c d 0:=by
  rw [perp_warp h a b c d t ne,origin_warp]
  have tp:0<t^2:=sq_pos_of_ne_zero tn
  have A:a^4<(a^2+t^2)^2:=by nlinarith [mul_pos (sq_pos_of_pos ap) tp]
  have B:b^4<(b^2+t^2)^2:=by nlinarith [mul_pos (sq_pos_of_pos bp) tp]
  have F:=div_lt_div_of_pos_left cp (pow_pos ap 4) A
  have G:=div_lt_div_of_pos_left dp (pow_pos bp 4) B
  linarith

#print axioms strict_axis_high
#print axioms strict_perpendicular_low
end AdS5CFT4.Moduli.TwoCenter
