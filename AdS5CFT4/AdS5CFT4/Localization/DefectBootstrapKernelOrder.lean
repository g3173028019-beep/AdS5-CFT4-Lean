import AdS5CFT4.Localization.DefectBootstrapCrossRatioOrder
import AdS5CFT4.Localization.DefectBootstrapMeasure
/-! Strict likelihood-ratio ordering of the original Int2 kernels in
the actual long dimension. The extra real factor x^(Δ−1) makes the
order strict, even though the positive hypergeometric comparison alone
was only weak. The weight connecting Int1 to Int2 is strictly decreasing. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.DefectBootstrap

theorem weight_antitone{x y:ℝ}(X:0<x)(Y:x<y)(Z:y<1/2):
    weight y<weight x:=by
  have A:0<1-x:=by linarith
  have B:0<1-y:=by linarith
  have U:0<y:=X.trans Y
  have E:x*(1-x)<y*(1-y):=by
    have P:=mul_pos (sub_pos.mpr Y) (show 0<1-x-y by linarith)
    nlinarith only [P]
  have H(t:ℝ)(T:t≠0)(J:1-t≠0):weight t=1/(t*(1-t))-1:=by
    unfold weight
    field_simp [T,J] <;>ring
  rw [H x X.ne' A.ne',H y U.ne' B.ne']
  exact sub_lt_sub_right (one_div_lt_one_div_of_lt (mul_pos X A) E) _

theorem strict_kernel_order{a b x y:ℝ}(A:1<a)(B:a<b)(X:0<x)(Y:x<y)(Z:y<1/2):
    K2 b x*K2 a y<K2 b y*K2 a x:=by
  have BB:=A.trans B
  have U:0<y:=X.trans Y
  have L:x<1/2:=Y.trans Z
  have C:=hypergeom_cross_order A B X.le Y.le Z.le
  have HX:0<H b x:=lt_of_lt_of_le zero_lt_one (H_half_bounds BB X.le L.le).1
  have HY:0<H a y:=lt_of_lt_of_le zero_lt_one (H_half_bounds A U.le Z.le).1
  have P:x^(b-a)<y^(b-a):=rpow_lt_rpow X.le Y (sub_pos.mpr B)
  have J:x^(b-a)*(H b x*H a y)<y^(b-a)*(H b y*H a x):=
    (mul_lt_mul_of_pos_right P (mul_pos HX HY)).trans_le
      (mul_le_mul_of_nonneg_left C (rpow_nonneg U.le _))
  let c:ℝ:=(1-2*x)*(1-2*y)/((a-1)*(b-1))*x^(a-1)*y^(a-1)
  have c0:0<c:=by
    unfold c
    have Z1:0<1-2*x:=by linarith
    have Z2:0<1-2*y:=by linarith
    have A1:0<a-1:=by linarith
    have B1:0<b-1:=by linarith
    positivity
  have E(t:ℝ)(T:0<t):t^(b-1)=t^(a-1)*t^(b-a):=by
    rw [←rpow_add T];congr 1;ring
  have F:K2 b x*K2 a y=c*(x^(b-a)*(H b x*H a y)):=by
    rw [K2_actual X,K2_actual U,E x X]
    unfold c
    field_simp [sub_ne_zero.mpr A.ne',sub_ne_zero.mpr BB.ne'] <;>ring
  have G:K2 b y*K2 a x=c*(y^(b-a)*(H b y*H a x)):=by
    rw [K2_actual U,K2_actual X,E y U]
    unfold c
    field_simp [sub_ne_zero.mpr A.ne',sub_ne_zero.mpr BB.ne'] <;>ring
  rw [F,G]
  exact mul_lt_mul_of_pos_left J c0

#print axioms weight_antitone
#print axioms strict_kernel_order
end AdS5CFT4.Localization.DefectBootstrap
