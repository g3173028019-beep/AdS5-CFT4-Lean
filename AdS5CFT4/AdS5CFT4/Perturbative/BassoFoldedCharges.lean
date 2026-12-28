import AdS5CFT4.Perturbative.BassoFoldedGeometry
/-! # Small-spin energy slope from the folded string, at fixed positive J/√λ
The Noether currents are the actual target-space Killing vectors paired
with the two angular tangents. Integrate them over the full folded string
using the genuine conformal Jacobian, then regularize the 0/0 limit by
the identity κ²−ν²=q² A². No Bessel functions enter this file. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.WithJ
open Real Filter MeasureTheory Set Penrose
open scoped Topology
set_option linter.unusedSimpArgs false
def energyN (T ν q t:ℝ):=T*mean (fun θ=> -amb (frame (K ν q) (W ν q) t 0 (c q θ) 0 0)
    (Vt q (K ν q) (W ν q) t θ)*jac q (kappa q) θ)
def spinN (T ν q t:ℝ):=T*mean (fun θ=> amb (frame (K ν q) (W ν q) t 0 0 0 (r q θ))
    (Vt q (K ν q) (W ν q) t θ)*jac q (kappa q) θ)
def chargeN (T ν q t:ℝ):=T*mean (fun θ=>inner ℝ (rot ν t) (yT ν t)*jac q (kappa q) θ)
theorem mean_const (a:ℝ) (f:ℝ→ℝ):mean (fun θ=>a*f θ)=a*mean f:=by unfold mean;rw [intervalIntegral.integral_const_mul];ring
theorem mean_add {f g:ℝ→ℝ} (F:Continuous f) (G:Continuous g):mean (fun θ=>f θ+g θ)=mean f+mean g:=by
  unfold mean;rw [intervalIntegral.integral_add (F.intervalIntegrable _ _) (G.intervalIntegrable _ _)];ring
theorem Apos {q:ℝ} (Q:0<q):0<A q:=by
  have H:=kappa_pos Q;rw [A_normalization] at H;exact pos_of_mul_pos_right H Q.le
theorem Bpos (q:ℝ):0<B q:=by
  let f:=fun θ=>sin θ^2/c q θ
  have C:Continuous f:=(Real.continuous_sin.pow 2).div (cont_c q) (fun t=>(c_pos _ _).ne')
  have V:=fourfold f C (fun x=>by simp [f,c_shift,sin_add_pi]) (fun x=>by simp [f,c_reflect,sin_pi_sub])
  have I:0<quarter f:=by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (C.intervalIntegrable _ _) _ (by positivity)
    intro x h;dsimp [f];exact div_pos (pow_pos (sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos])) _) (c_pos _ _)
  unfold B mean;change 0<(2*π)⁻¹*(∫θ in (0:ℝ)..2*π,f θ);rw [V];positivity

theorem measured_three (T ν:ℝ) {q:ℝ} (Q:0<q) (t:ℝ):
    energyN T ν q t=T*K ν q*(1+q^2*B q/A q) ∧
    spinN T ν q t=T*W ν q*(q^2*B q/A q) ∧ chargeN T ν q t=T*ν:=by
  let F:=fun θ=>(c q θ)⁻¹
  let Z:=fun θ=>sin θ^2/c q θ
  have cf:Continuous F:=(cont_c q).inv₀ (fun t=>(c_pos _ _).ne')
  have cz:Continuous Z:=(Real.continuous_sin.pow 2).div (cont_c q) (fun t=>(c_pos _ _).ne')
  have A0:=(Apos Q).ne'
  have D (θ:ℝ):jac q (kappa q) θ=F θ/A q:=by
    unfold jac F;rw [A_normalization];field_simp [Q.ne',A0,(c_pos q θ).ne']
  have E (θ:ℝ):-amb (frame (K ν q) (W ν q) t 0 (c q θ) 0 0) (Vt q (K ν q) (W ν q) t θ)*jac q (kappa q) θ=
      (K ν q/A q)*(F θ+q^2*Z θ):=by
    simp only [Vt,frame_pair,D,F,Z,zero_mul,add_zero,zero_add];field_simp [A0,(c_pos q θ).ne']
    have H:=c_sq q θ;unfold r at H;linear_combination K ν q*H
  have S (θ:ℝ):amb (frame (K ν q) (W ν q) t 0 0 0 (r q θ)) (Vt q (K ν q) (W ν q) t θ)*jac q (kappa q) θ=
      (W ν q*q^2/A q)*Z θ:=by
    simp only [Vt,frame_pair,D,F,Z,r,zero_mul,add_zero,zero_add];ring
  have J (θ:ℝ):inner ℝ (rot ν t) (yT ν t)*jac q (kappa q) θ=(ν/A q)*F θ:=by
    rw [(sphere_row _ _).2.2,D];ring
  unfold energyN spinN chargeN
  simp only [E,S,J,mean_const,mean_add cf (continuous_const.mul cz)]
  have meanSplit:mean (fun θ=>F θ+q^2*Z θ)=mean F+q^2*mean Z:=by
    rw [mean_add (f:=F) (g:=fun θ=>q^2*Z θ) cf (continuous_const.mul cz),mean_const]
  rw [meanSplit]
  change T*(K ν q/A q*(A q+q^2*B q))=_ ∧ T*(W ν q*q^2/A q*B q)=_ ∧ T*(ν/A q*A q)=_
  constructor;·field_simp [A0]
  constructor;·ring
  field_simp [A0]

def smoothSlope (ν q:ℝ):=(A q^3/((K ν q+ν)*B q)+K ν q)/W ν q
theorem slope_exact {T ν q:ℝ} (P:0<T) (V:0<ν) (Q:0<q) (t:ℝ):
    (energyN T ν q t-chargeN T ν q t)/spinN T ν q t=smoothSlope ν q:=by
  obtain ⟨E,S,J⟩:=measured_three T ν Q t;rw [E,S,J]
  have ap:=Apos Q;have bp:=Bpos q
  have k0:0≤K ν q:=sqrt_nonneg _
  have w0:0<W ν q:=by unfold W;positivity
  unfold smoothSlope;field_simp [P.ne',Q.ne',ap.ne',bp.ne',w0.ne',show K ν q+ν≠0 by positivity]
  linear_combination A q*K_sq ν q

theorem folded_slope {T ν:ℝ} (P:0<T) (V:0<ν) (t:ℝ):
    Tendsto (fun q=>(energyN T ν q t-chargeN T ν q t)/spinN T ν q t) (𝓝[>] 0) (𝓝 (√(1+ν^2)/ν)):=by
  have K0:K ν 0=ν:=by simp [K,sqrt_sq V.le]
  have W0:W ν 0=√(1+ν^2):=by simp [W,zero_data.1,add_comm]
  have ac:=A_cont
  have Kc:Continuous (K ν):=by unfold K;fun_prop
  have Wc:Continuous (W ν):=by unfold W;fun_prop
  have Sc:ContinuousAt (smoothSlope ν) 0:=by
    unfold smoothSlope;apply ContinuousAt.div
    · apply ContinuousAt.add _ Kc.continuousAt;apply ContinuousAt.div (A_cont.pow 3).continuousAt ((Kc.add continuous_const).mul B_cont).continuousAt
      change (K ν 0+ν)*B 0≠0;rw [K0,zero_data.2];positivity
    · exact Wc.continuousAt
    · change W ν 0≠0;rw [W0];positivity
  have Z:smoothSlope ν 0=√(1+ν^2)/ν:=by
    unfold smoothSlope;rw [zero_data.1,zero_data.2,K0,W0]
    have E:=Real.sq_sqrt (by positivity:0≤1+ν^2)
    field_simp [V.ne',show √(1+ν^2)≠0 by positivity];nlinarith only [E]
  have H:Tendsto (smoothSlope ν) (𝓝[>] 0) (𝓝 (smoothSlope ν 0)):=Sc.tendsto.mono_left nhdsWithin_le_nhds;rw [Z] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with q h;exact (slope_exact P V h t).symm
end AdS5CFT4.Perturbative.GKP.WithJ
#print axioms AdS5CFT4.Perturbative.GKP.WithJ.measured_three
#print axioms AdS5CFT4.Perturbative.GKP.WithJ.folded_slope
