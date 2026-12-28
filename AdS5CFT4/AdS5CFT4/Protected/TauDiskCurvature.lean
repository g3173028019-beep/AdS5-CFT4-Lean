import AdS5CFT4.Protected.TauDiskCoordinates

/-! The conformal scalar metric arising from the canonical action
has actual constant negative target curvature. The connection
is derived from its real directional derivatives, then one
independent two-dimensional sectional curvature component.
An overall Zamolodchikov metric multiplier C rescales curvature
to −1/C; identifying a particular interacting CFT metric multiplier
requires the usual protected correlator input separately. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Disk.Geometry
open Finset Real
open scoped BigOperators
abbrev I:=Fin 2
def gap(x y:ℝ):ℝ:=1-(x^2+y^2)/4
def cell(x y:ℝ)(i:I):ℝ:=![x,y] i
def delta(i j:I):ℝ:=if i=j then 1 else 0
def metric(C x y:ℝ)(i j:I):ℝ:=C*delta i j/(gap x y)^2
def invMetric(C x y:ℝ)(i j:I):ℝ:=(gap x y)^2*delta i j/C
def along(x y:ℝ)(i:I)(t:ℝ):ℝ×ℝ:=
  (x+t*delta i 0,y+t*delta i 1)
def dmetric(C x y:ℝ)(i j k:I):ℝ:=deriv
   (fun t=>metric C (along x y i t).1 (along x y i t).2 j k) 0
lemma gap_pos {x y:ℝ}(h:x^2+y^2<4):0<gap x y:=by unfold gap;linarith
lemma gap_diff (x y:ℝ)(i:I):HasDerivAt
   (fun t=>gap (along x y i t).1 (along x y i t).2) (-cell x y i/2) 0:=by
  fin_cases i
  · have H:HasDerivAt (fun t:ℝ=>x+t) 1 0:=by convert (hasDerivAt_id' 0).const_add x using 1 <;>simp
    have E:=((H.pow 2).add_const (y^2)).div_const 4
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub E using 1 <;>simp [gap,along,delta,cell] <;>ring
  · have H:HasDerivAt (fun t:ℝ=>y+t) 1 0:=by convert (hasDerivAt_id' 0).const_add y using 1 <;>simp
    have E:=((H.pow 2).const_add (x^2)).div_const 4
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).fun_sub E using 1 <;>simp [gap,along,delta,cell] <;>ring
theorem actual_dmetric(C x y:ℝ)(h:x^2+y^2<4)(i j k:I):
    dmetric C x y i j k=C*delta j k*cell x y i/(gap x y)^3:=by
  have H:=gap_diff x y i
  have D:gap x y≠0:=(gap_pos h).ne'
  have E:((fun t=>gap (along x y i t).1 (along x y i t).2)^2) 0≠0:=by simp [along,D]
  have J:=((hasDerivAt_const (0:ℝ) (C*delta j k)).div (H.pow 2) E).deriv
  unfold dmetric metric
  convert J using 1
  simp only [Pi.pow_apply,along,zero_mul,add_zero,Nat.cast_ofNat,pow_one,Nat.reduceSub,zero_mul,zero_sub]
  field_simp [D] <;>ring
def alpha(x y:ℝ)(i:I):ℝ:=cell x y i/(2*gap x y)
theorem inverse_pair (C x y:ℝ)(hc:0<C)(h:x^2+y^2<4)(i j:I):
    (∑l:I,invMetric C x y i l*metric C x y l j)=delta i j:=by
  have D:gap x y≠0:=(gap_pos h).ne'
  fin_cases i <;>fin_cases j <;>simp [Fin.sum_univ_two,invMetric,metric,delta] <;>
    field_simp [D,hc.ne'] <;>ring
lemma canonical_metric_lag{n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n):
    canonicalLag g x y p q=-(metric 1 x y 0 0*contract g p p+
      metric 1 x y 1 1*contract g q q)/2:=by
  unfold canonicalLag metric gap
  norm_num [delta]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
def connection(x y:ℝ)(k i j:I):ℝ:=delta k j*alpha x y i+delta k i*alpha x y j-delta i j*alpha x y k
def christoffel(C x y:ℝ)(k i j:I):ℝ:=
  (∑l:I,invMetric C x y k l*(dmetric C x y i l j+dmetric C x y j l i-dmetric C x y l i j))/2
theorem original_connection(C x y:ℝ)(hc:0<C)(h:x^2+y^2<4)(k i j:I):
    christoffel C x y k i j=connection x y k i j:=by
  unfold christoffel invMetric connection alpha
  simp_rw [actual_dmetric C x y h]
  have D:gap x y≠0:=(gap_pos h).ne'
  fin_cases k <;>fin_cases i <;>fin_cases j <;>
    simp [Fin.sum_univ_two,delta,cell] <;>field_simp [D,hc.ne'] <;>ring
def alpha00(x y:ℝ):ℝ:=deriv (fun t:ℝ=>alpha t y 0) x
def alpha11(x y:ℝ):ℝ:=deriv (fun t:ℝ=>alpha x t 1) y
lemma dx (x y:ℝ):HasDerivAt (fun t:ℝ=>gap t y) (-x/2) x:=by
  unfold gap
  convert (hasDerivAt_const x (1:ℝ)).fun_sub (((hasDerivAt_id' x).pow 2).add_const (y^2)|>.div_const 4) using 1 <;>simp <;>ring
lemma dy (x y:ℝ):HasDerivAt (fun t:ℝ=>gap x t) (-y/2) y:=by
  unfold gap
  convert (hasDerivAt_const y (1:ℝ)).fun_sub (((hasDerivAt_id' y).pow 2).const_add (x^2)|>.div_const 4) using 1 <;>simp <;>ring
lemma alpha00_actual (x y:ℝ)(h:x^2+y^2<4):
    alpha00 x y=1/(2*gap x y)+x^2/(4*(gap x y)^2):=by
  have D:gap x y≠0:=(gap_pos h).ne'
  have H:=((hasDerivAt_id' x).fun_div ((dx x y).const_mul 2) (by simp [D])).deriv
  unfold alpha00 alpha
  simp only [cell,Matrix.cons_val_zero]
  rw [H]
  field_simp [D]
  ring
lemma alpha11_actual (x y:ℝ)(h:x^2+y^2<4):
    alpha11 x y=1/(2*gap x y)+y^2/(4*(gap x y)^2):=by
  have D:gap x y≠0:=(gap_pos h).ne'
  have H:=((hasDerivAt_id' y).fun_div ((dy x y).const_mul 2) (by simp [D])).deriv
  unfold alpha11 alpha
  simp only [cell,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [H]
  field_simp [D]
  ring
def R0101 (x y:ℝ):ℝ:=
  deriv (fun t=>connection t y 0 1 1) x-deriv (fun t=>connection x t 0 0 1) y+
   ∑k:I,(connection x y 0 0 k*connection x y k 1 1-
     connection x y 0 1 k*connection x y k 0 1)
theorem curvature_component (x y:ℝ)(h:x^2+y^2<4):
    R0101 x y= -1/(gap x y)^2:=by
  unfold R0101
  have E:(fun t=>connection t y 0 1 1)=fun t=> -alpha t y 0:=by funext t;simp [connection,delta]
  have F:(fun t=>connection x t 0 0 1)=fun t=>alpha x t 1:=by funext t;simp [connection,delta]
  rw [E,F,deriv.fun_neg,←alpha00,←alpha11,alpha00_actual x y h,alpha11_actual x y h]
  simp only [Fin.sum_univ_two]
  simp only [connection,delta,show (0:I)≠1 by decide,show (1:I)≠0 by decide,if_true,if_false,
    mul_one,one_mul,mul_zero,zero_mul,zero_add,add_zero,sub_zero,zero_sub]
  have D:gap x y≠0:=(gap_pos h).ne'
  field_simp [D]
  unfold gap
  ring
def sectional(C x y:ℝ):ℝ:=metric C x y 0 0*R0101 x y/(metric C x y 0 0*metric C x y 1 1)
theorem actual_curvature (C x y:ℝ)(hc:0<C)(h:x^2+y^2<4):
    sectional C x y= -1/C:=by
  rw [sectional,curvature_component x y h]
  unfold metric
  simp [delta]
  field_simp [hc.ne',(gap_pos h).ne'] <;>ring
#print axioms original_connection
#print axioms actual_curvature
end AdS5CFT4.Protected.Tau.Disk.Geometry
