import AdS5CFT4.Perturbative.BassoFoldedCharges
import AdS5CFT4.Perturbative.GKPShortRegge

/-! Small-spin second-order classical folded string at nonzero sphere
charge J=Tν. Reuse the proven uniform elliptic integral expansion only
after identifying A,B with the actual fourfold Noether densities.
The perturbation parameter is q², not an assumed analytic continuation
in the quantum spin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.WithJ
open Real Filter Set
open scoped Topology
open AdS5CFT4.Perturbative.GKP.Short (rightZero q_pos q_zero)
set_option backward.isDefEq.respectTransparency false

theorem A_from_short {q:ℝ}(Q:0<q):A q=Short.A q:=by
  unfold Short.A
  rw [Short.actual_I0_scaled Q]
  unfold A mean
  rw [fourfold (fun θ=>(c q θ)⁻¹) ((cont_c q).inv₀ (fun t=>(c_pos _ _).ne'))
    (fun x=>by rw [c_shift]) (fun x=>by rw [c_reflect])]
  simp_rw [one_div]
  ring

theorem B_from_short {q:ℝ}(Q:0<q):B q=Short.B q:=by
  unfold Short.B
  rw [Short.actual_I2_scaled Q]
  unfold B mean
  rw [fourfold (fun θ=>sin θ^2/c q θ)
    ((Real.continuous_sin.pow 2).div (cont_c q) (fun t=>(c_pos _ _).ne'))
    (fun x=>by simp [c_shift,sin_add_pi]) (fun x=>by simp [c_reflect,sin_pi_sub])]
  ring

theorem A_first:Tendsto (fun q=>(A q-1)/q^2) rightZero (𝓝 (-1/4)):=by
  apply Short.A_correction.congr'
  filter_upwards [q_pos] with q Q
  rw [A_from_short Q]

theorem B_first:Tendsto (fun q=>(B q-1/2)/q^2) rightZero (𝓝 (-3/16)):=by
  apply Short.B_correction.congr'
  filter_upwards [q_pos] with q Q
  rw [B_from_short Q]

theorem A_zero:Tendsto A rightZero (𝓝 1):=by
  apply Short.A_limit.congr'
  filter_upwards [q_pos] with q Q
  exact (A_from_short Q).symm

theorem B_zero:Tendsto B rightZero (𝓝 (1/2)):=by
  apply Short.B_limit.congr'
  filter_upwards [q_pos] with q Q
  exact (B_from_short Q).symm

def w0(ν:ℝ):ℝ:=sqrt (1+ν^2)
theorem w0_pos(ν:ℝ):0<w0 ν:=by unfold w0;positivity
theorem w0_sq(ν:ℝ):w0 ν^2=1+ν^2:=by unfold w0;rw [sq_sqrt (by positivity)]

theorem K_zero {ν:ℝ}(V:0<ν):Tendsto (K ν) rightZero (𝓝 ν):=by
  have H:=((q_zero.pow 2).mul (A_zero.pow 2)).const_add (ν^2)
  have E:=H.sqrt
  change Tendsto (fun q=>sqrt (ν^2+q^2*A q^2)) rightZero (𝓝 ν)
  simpa [sqrt_sq V.le] using E

theorem W_zero(ν:ℝ):Tendsto (W ν) rightZero (𝓝 (w0 ν)):=by
  have H:=(((q_zero.pow 2).const_add 1).mul (A_zero.pow 2)).const_add (ν^2)
  have E:=H.sqrt
  change Tendsto (fun q=>sqrt (ν^2+(1+q^2)*A q^2)) rightZero (𝓝 (w0 ν))
  simpa [w0,add_comm] using E

theorem K_first {ν:ℝ}(V:0<ν):
    Tendsto (fun q=>(K ν q-ν)/q^2) rightZero (𝓝 (1/(2*ν))):=by
  have H:=(A_zero.pow 2).div ((K_zero V).add_const ν) (by positivity)
  rw [show (1:ℝ)^2/(ν+ν)=1/(2*ν) by ring] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  have N:K ν q+ν≠0:=by unfold K;positivity
  change A q^2/(K ν q+ν)=(K ν q-ν)/q^2
  field_simp [N,Q.ne']
  linear_combination -(K_sq ν q)

theorem W_first(ν:ℝ):
    Tendsto (fun q=>(W ν q-w0 ν)/q^2) rightZero (𝓝 (1/(4*w0 ν))):=by
  have H:=((A_first.mul (A_zero.add_const 1)).add (A_zero.pow 2)).div
    ((W_zero ν).add_const (w0 ν)) (by positivity [w0_pos ν])
  rw [show ((-1/4:ℝ)*(1+1)+1^2)/(w0 ν+w0 ν)=1/(4*w0 ν) by ring] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  have Wn:0≤W ν q:=sqrt_nonneg _
  have N:W ν q+w0 ν≠0:=(add_pos_of_nonneg_of_pos Wn (w0_pos ν)).ne'
  change ((A q-1)/q^2*(A q+1)+A q^2)/(W ν q+w0 ν)=(W ν q-w0 ν)/q^2
  field_simp [N,Q.ne']
  linear_combination -(W_sq ν q)+(w0_sq ν)

#print axioms A_first
#print axioms B_first
#print axioms W_first
end AdS5CFT4.Perturbative.GKP.WithJ
