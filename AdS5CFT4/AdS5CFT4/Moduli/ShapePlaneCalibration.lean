import AdS5CFT4.Moduli.ShapePlaneGram
/-! A uniform calibration for genuine static graph competitors. The dual
vector is t ∇H, not t ∇Y, so that its work on every competitor is fixed
by the linear Jacobi equation and the prescribed boundary data. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real
private theorem scalar_loss {a:ℝ}(ha:0≤a)(hb:a≤1):
    1-a/2-a^2/2≤sqrt (1-a):=by
  have e:=Real.sq_sqrt (sub_nonneg.mpr hb)
  have s:=Real.sqrt_nonneg (1-a)
  have u:sqrt (1-a)≤1:=by nlinarith
  have w:1-sqrt (1-a)≤a:=by nlinarith [mul_nonneg s (sub_nonneg.mpr u)]
  have j:=mul_self_le_mul_self (sub_nonneg.mpr u) w
  nlinarith
theorem trial_upper (t:ℝ)(g:V):
    sqrt (1+dot (path 0 g t) (path 0 g t))≤1+t^2*dot g g/2:=by
  have p:=positive_norm g
  have n:=mul_nonneg (sq_nonneg t) p
  have h:=Real.sq_sqrt (show 0≤1+t^2*dot g g by linarith)
  rw [square_along];simp only [dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero,zero_add] at *
  nlinarith [sq_nonneg (t^2*(∑i:Fin 3,g i*g i)/2)]
theorem dual_support (t:ℝ)(g p:V)(small:t^2*dot g g≤1):
    t*dot g p+sqrt (1-t^2*dot g g)≤sqrt (1+dot p p):=by
  let v:Fin 4→ℝ:=![sqrt (1-t^2*dot g g),t*g 0,t*g 1,t*g 2]
  let w:Fin 4→ℝ:=![1,p 0,p 1,p 2]
  have h:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have vnorm:(∑i:Fin 4,v i^2)=1:=by
    simp [v,Fin.sum_univ_four,Real.sq_sqrt (sub_nonneg.mpr small)];simp [dot,Fin.sum_univ_three];ring
  have wnorm:(∑i:Fin 4,w i^2)=1+dot p p:=by
    simp [w,Fin.sum_univ_four,dot,Fin.sum_univ_three];ring
  have prod:(∑i:Fin 4,v i*w i)=t*dot g p+sqrt (1-t^2*dot g g):=by
    simp [v,w,Fin.sum_univ_four,dot,Fin.sum_univ_three];ring
  rw [vnorm,wnorm,prod,one_mul] at h
  have e:=Real.sq_sqrt (show 0≤1+dot p p by linarith [positive_norm p])
  nlinarith [sqrt_nonneg (1+dot p p)]
theorem dual_lower (t:ℝ)(g p:V)(small:t^2*dot g g≤1):
    1+t*dot g p-t^2*dot g g/2-t^4*(dot g g)^2/2≤sqrt (1+dot p p):=by
  have s:=scalar_loss (mul_nonneg (sq_nonneg t) (positive_norm g)) small
  linarith only [dual_support t g p small, show (t^2*dot g g)^2=t^4*dot g g^2 by ring,s]
#print axioms trial_upper
#print axioms dual_lower
end AdS5CFT4.Moduli.Shape
