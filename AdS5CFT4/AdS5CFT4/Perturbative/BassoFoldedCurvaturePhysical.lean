import AdS5CFT4.Perturbative.BassoFoldedCurvatureSlope

/-! Actual classical curvature at fixed positive sphere density ν=J/T,
T=√λ. The physical spin S is the measured Noether integral, not q²
or an independently assigned parameter. Re-express the classical
coefficient at J fixed and compare its strong leading scaling with
1402.0871 Eq.(6.15). The two-step classical coefficient limit does
not justify uniform continuation of the full quantum curvature. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.WithJ
open Real Filter Set
open scoped Topology
open AdS5CFT4.Perturbative.GKP.Short (rightZero q_pos q_zero)
set_option backward.isDefEq.respectTransparency false

def spinScaled(T ν q:ℝ):ℝ:=T*W ν q*B q/A q

theorem spin_scaled_zero {T ν:ℝ}(P:0<T):
    Tendsto (spinScaled T ν) rightZero (𝓝 (T*w0 ν/2)):=by
  have H:=(((W_zero ν).const_mul T).mul B_zero).div A_zero (by norm_num)
  rw [show T*w0 ν*(1/2)/1=T*w0 ν/2 by ring] at H
  exact H

theorem actual_curvature {T ν:ℝ}(P:0<T)(V:0<ν)(t:ℝ):
    Tendsto (fun q=>(energyN T ν q t-chargeN T ν q t-(w0 ν/ν)*spinN T ν q t)/
      (spinN T ν q t)^2) rightZero
      (𝓝 (-(ν^2+2)/(4*T*ν^3*(1+ν^2)))):=by
  have H:=(slope_first V).div (spin_scaled_zero (ν:=ν) P) (by positivity [w0_pos ν])
  rw [show (-(ν^2+2)/(8*ν^3*w0 ν))/(T*w0 ν/2)=
    -(ν^2+2)/(4*T*ν^3*(1+ν^2)) by
      have J:w0 ν≠0:=(w0_pos ν).ne'
      field_simp [J,P.ne',V.ne',show 1+ν^2≠0 by positivity]
      linear_combination 8*(w0_sq ν)] at H
  apply H.congr'
  filter_upwards [q_pos] with q Q
  change ((smoothSlope ν q-w0 ν/ν)/q^2)/(spinScaled T ν q)=_
  have Spin:spinN T ν q t=q^2*spinScaled T ν q:=by
    rw [(measured_three T ν Q t).2.1]
    unfold spinScaled
    ring
  have Sp:0<spinScaled T ν q:=by
    unfold spinScaled
    exact div_pos (mul_pos (mul_pos P (by unfold W;positivity)) (Bpos q)) (Apos Q)
  have N:spinN T ν q t≠0:=by rw [Spin];positivity
  have E:energyN T ν q t-chargeN T ν q t=(smoothSlope ν q)*spinN T ν q t:=
    (div_eq_iff N).1 (slope_exact P V Q t)
  -- use exact slope directly; no formal inverse q(S)
  rw [E]
  rw [Spin]
  field_simp [Q.ne',Sp.ne',V.ne'] <;> ring

def classicalCoefficient(T J:ℝ):ℝ:=
  -T^2*(J^2+2*T^2)/(4*J^3*(J^2+T^2))

theorem physical_coefficient {T J:ℝ}(P:0<T)(V:0<J):
    -( (J/T)^2+2)/(4*T*(J/T)^3*(1+(J/T)^2))=classicalCoefficient T J:=by
  unfold classicalCoefficient
  have D:0<J^2+T^2:=by positivity
  have A:0<1+(J/T)^2:=by positivity
  field_simp [D.ne',A.ne',P.ne',V.ne'] <;>ring

theorem classical_strong_coefficient {J:ℝ}(V:0<J):
    Tendsto (fun T:ℝ=> classicalCoefficient T J/T^2) atTop (𝓝 (-1/(2*J^3))):=by
  have U:Tendsto (fun T:ℝ=>J^2/T^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using
      ((tendsto_inv_atTop_zero.pow 2).const_mul (J^2))
  have H:=((U.const_add 2).neg.div (U.const_add 1) (by norm_num)).div_const (4*J^3)
  rw [show (-(2+0:ℝ))/(1+0)/(4*J^3)= -1/(2*J^3) by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T P
  change (-(2+J^2/T^2))/(1+J^2/T^2)/(4*J^3)=_
  unfold classicalCoefficient
  have A:J^2/T^2+1≠0:=by positivity
  field_simp [P.ne',V.ne',A,show J^2+T^2≠0 by positivity] <;>ring

#print axioms actual_curvature
#print axioms physical_coefficient
#print axioms classical_strong_coefficient
end AdS5CFT4.Perturbative.GKP.WithJ
