import AdS5CFT4.Perturbative.BassoFoldedCurvatureJets

/-! Actual next term in the regularized physical slope
(E−J)/S. All q² coefficients below are limits of the Noether
elliptic readouts; no assumed formal Taylor expansion in S. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.WithJ
open Real Filter Set
open scoped Topology
open AdS5CFT4.Perturbative.GKP.Short (rightZero q_pos q_zero)
set_option backward.isDefEq.respectTransparency false

def den(ν q:ℝ):ℝ:=(K ν q+ν)*B q
def num(ν q:ℝ):ℝ:=A q^3/den ν q+K ν q

theorem den_pos {ν:ℝ}(V:0<ν)(q:ℝ):0<den ν q:=by
  unfold den
  exact mul_pos (add_pos_of_nonneg_of_pos (sqrt_nonneg _) V) (Bpos q)

theorem den_zero {ν:ℝ}(V:0<ν):
    Tendsto (den ν) rightZero (𝓝 ν):=by
  have H:=((K_zero V).add_const ν).mul B_zero
  rw [show (ν+ν)*(1/2)=ν by ring] at H
  exact H

theorem den_first {ν:ℝ}(V:0<ν):
    Tendsto (fun q=>(den ν q-ν)/q^2) rightZero (𝓝 (1/(4*ν)-3*ν/8)):=by
  have H:=((K_first V).mul B_zero).add (B_first.const_mul (2*ν))
  rw [show (1/(2*ν))*(1/2)+2*ν*(-3/16)=1/(4*ν)-3*ν/8 by ring] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  change (K ν q-ν)/q^2*B q+2*ν*((B q-1/2)/q^2)=(den ν q-ν)/q^2
  unfold den
  field_simp [Q.ne'] <;> ring

theorem cube_first:Tendsto (fun q=>(A q^3-1)/q^2) rightZero (𝓝 (-3/4)):=by
  have H:=A_first.mul (((A_zero.pow 2).add A_zero).add_const 1)
  rw [show (-1/4:ℝ)*(1^2+1+1) = -3/4 by norm_num] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  change (A q-1)/q^2*(A q^2+A q+1)=(A q^3-1)/q^2
  ring

theorem num_first {ν:ℝ}(V:0<ν):
    Tendsto (fun q=>(num ν q-(1/ν+ν))/q^2) rightZero
      (𝓝 (1/(8*ν)-1/(4*ν^3))):=by
  have H:=((((cube_first.const_mul ν).sub (den_first V)).div
    ((den_zero V).const_mul ν) (by positivity)).add (K_first V))
  rw [show (ν*(-3/4)-(1/(4*ν)-3*ν/8))/(ν*ν)+1/(2*ν)=
    1/(8*ν)-1/(4*ν^3) by field_simp [V.ne'];ring] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  change (ν*((A q^3-1)/q^2)-(den ν q-ν)/q^2)/(ν*den ν q)+(K ν q-ν)/q^2=
    (num ν q-(1/ν+ν))/q^2
  unfold num
  field_simp [V.ne',Q.ne',(den_pos V q).ne'] <;> ring

theorem slope_first {ν:ℝ}(V:0<ν):
    Tendsto (fun q=>(smoothSlope ν q-w0 ν/ν)/q^2) rightZero
      (𝓝 (-(ν^2+2)/(8*ν^3*w0 ν))):=by
  have H:=(((num_first V).const_mul (w0 ν)).sub
    ((W_first ν).const_mul (1/ν+ν))).div ((W_zero ν).const_mul (w0 ν))
      (by positivity [w0_pos ν])
  have V0:w0 ν≠0:=(w0_pos ν).ne'
  rw [show (w0 ν*(1/(8*ν)-1/(4*ν^3))-(1/ν+ν)*(1/(4*w0 ν)))/
      (w0 ν*w0 ν)=-(ν^2+2)/(8*ν^3*w0 ν) by
    field_simp [V.ne',V0]
    linear_combination 8*ν^2*(w0_sq ν)] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  change (w0 ν*((num ν q-(1/ν+ν))/q^2)-(1/ν+ν)*((W ν q-w0 ν)/q^2))/
    (w0 ν*W ν q)=(smoothSlope ν q-w0 ν/ν)/q^2
  have Wp:0<W ν q:=by unfold W;positivity
  have E0:w0 ν/ν=(1/ν+ν)/w0 ν:=by
    calc
      _=(w0 ν)^2/(ν*w0 ν):=by field_simp [V.ne',V0]
      _=_:=by rw [w0_sq];field_simp [V.ne',V0] <;>ring
  rw [E0]
  have KP:K ν q+ν≠0:=(add_pos_of_nonneg_of_pos (sqrt_nonneg _) V).ne'
  unfold smoothSlope num den
  field_simp [V.ne',V0,Wp.ne',Q.ne',(Bpos q).ne',KP] <;> ring

#print axioms slope_first
end AdS5CFT4.Perturbative.GKP.WithJ
