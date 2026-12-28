import AdS5CFT4.Moduli.RGGPPZFlow
/-! The GPPZ c-function vanishes at a genuinely singular end of
the specified five-dimensional solution. It is NOT a second AdS
fixed point. Compute the original scalar curvature before taking
the endpoint. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ
open Real Filter Set
open scoped Topology
theorem measured_Ricci_scalar {L u:ℝ}(lp:0<L)(up:0<u):
    scalarCurv (warp L) u=(16*Z L u^2-20)/(L^2*gap L u^2):=by
  have h:∀ᶠ t in 𝓝 u,HasDerivAt (warp L) (D L t) t:=(eventually_gt_nhds up).mono (fun t ht=>warp_jet lp ht)
  rw [actual_scalar_curvature h (warp_jet lp up) (D_jet lp up)]
  unfold D DD;ring
theorem real_IR_curvature {L:ℝ}(lp:0<L):
    Tendsto (fun u=>scalarCurv (warp L) u) (𝓝[>] 0) atBot:=by
  have g:Continuous (gap L):=by unfold gap Z;fun_prop
  have h:Tendsto (fun u=>L^2*gap L u^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have h1:ContinuousAt (fun u=>L^2*gap L u^2) 0:=(g.pow 2).const_mul _ |>.continuousAt
    simpa [gap,Z] using h1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply tendsto_atBot.mpr;intro B
  have hp:(0:ℝ)<4/(|B|+1):=by positivity
  filter_upwards [self_mem_nhdsWithin,(tendsto_order.1 h).2 _ hp] with u (up:0<u) small
  rw [measured_Ricci_scalar lp up]
  have pos:0<L^2*gap L u^2:=by positivity [gap_pos lp up]
  have z2:Z L u^2≤1:=by nlinarith [z_pos L u,z_lt lp up]
  apply (div_le_iff₀ pos).mpr
  have h1:= (lt_div_iff₀ (show 0 < |B| + 1 by positivity)).mp small
  have h2:=mul_le_mul_of_nonneg_right (neg_abs_le B) pos.le
  nlinarith only [z2,h1,h2,pos]
#print axioms measured_Ricci_scalar
#print axioms real_IR_curvature
end AdS5CFT4.Moduli.RGWall.GPPZ
