import AdS5CFT4.Gauge.STUCriticalDiffusion
/-! Physical distance-to-criticality limits in chemical-potential /
temperature, not merely coordinate κ. The finite nonzero transport
coefficient and susceptibility/divergence combine into the actual
critical slowing exponent 1/2 of this selected constitutive branch. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter Set
open scoped Topology
def distanceScale:ℝ:=π/(8*sqrt criticalBeta)
theorem distanceScale_pos:0<distanceScale:=by unfold distanceScale criticalBeta;positivity
theorem actual_distance_limit:
    Tendsto (fun x=>sqrt (criticalBeta-beta x)/(2-x^2)) (𝓝[<] criticalX) (𝓝 distanceScale):=by
  let C:=fun x:ℝ=>π/sqrt (2*(2+x^2)^2*(criticalBeta+beta x))
  have V:0<criticalBeta:=by unfold criticalBeta;positivity
  have B:0<beta criticalX:=by rw [critical_beta_value];exact V
  have H:ContinuousAt C criticalX:=by
    have N: sqrt (2*(2+criticalX^2)^2*(criticalBeta+beta criticalX))≠0:=by positivity
    unfold C
    have U:ContinuousAt beta criticalX:=by
      unfold beta;fun_prop (disch:=positivity)
    fun_prop (disch:=first | exact N | positivity)
  have E:C criticalX=distanceScale:=by
    unfold C distanceScale
    rw [critical_beta_value,show criticalX^2=2 from sq_sqrt (by norm_num)]
    have Q:2*(2+(2:ℝ))^2*(criticalBeta+criticalBeta)=8^2*criticalBeta:=by ring
    rw [Q,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num)]
  have T:=H.tendsto.mono_left (show 𝓝[<] criticalX≤𝓝 criticalX from nhdsWithin_le_nhds)
  rw [E] at T
  have P:∀ᶠ x in 𝓝[<] criticalX,0<x:=nhdsWithin_le_nhds (Ioi_mem_nhds (show 0<criticalX by unfold criticalX;positivity))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,P] with x xu xp
  exact (actual_sqrt_distance xp xu).symm
theorem susceptibility_exponent {G T:ℝ}(gp:0<G)(tp:0<T):
    Tendsto (fun x=>sqrt (criticalBeta-beta x)*susceptibility G T x) (𝓝[<] criticalX)
      (𝓝 (3*π*T^2/(4*G)*distanceScale)):=by
  have S:=(actual_susceptibility_critical gp tp).mul actual_distance_limit
  have P:∀ᶠ x in 𝓝[<] criticalX,0<x:=nhdsWithin_le_nhds (Ioi_mem_nhds (show 0<criticalX by unfold criticalX;positivity))
  apply S.congr'
  filter_upwards [self_mem_nhdsWithin,P] with x xu xp
  have X:0<2-x^2:=by unfold criticalX at xu;nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),mul_pos (sub_pos.mpr xu) (show 0<x+sqrt 2 by positivity)]
  field_simp [X.ne'] <;>ring
theorem diffusion_exponent {T:ℝ}(tp:0<T):
    Tendsto (fun x=>diffusionT T x/sqrt (criticalBeta-beta x)) (𝓝[<] criticalX)
      (𝓝 ((1/(6*π*T))/distanceScale)):=by
  have S:=(actual_critical_diffusion_scale tp).div actual_distance_limit distanceScale_pos.ne'
  have P:∀ᶠ x in 𝓝[<] criticalX,0<x:=nhdsWithin_le_nhds (Ioi_mem_nhds (show 0<criticalX by unfold criticalX;positivity))
  apply S.congr'
  filter_upwards [self_mem_nhdsWithin,P] with x xu xp
  have X:0<2-x^2:=by unfold criticalX at xu;nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),mul_pos (sub_pos.mpr xu) (show 0<x+sqrt 2 by positivity)]
  have B:0<criticalBeta-beta x:=sub_pos.mpr (subcritical_beta xp xu)
  change (diffusionT T x/(2-x^2))/(sqrt (criticalBeta-beta x)/(2-x^2))=diffusionT T x/sqrt (criticalBeta-beta x)
  field_simp [X.ne',(sqrt_pos.mpr B).ne'] <;>ring
theorem sigmaQ_fixedT (G T x:ℝ):sigmaQ G (fixedT_h T x) x=T*(2+x^2)/(32*G):=by
  unfold sigmaQ fixedT_h
  by_cases H:G=0
  · simp [H]
  · field_simp [H,pi_ne_zero,(root_pos x).ne',show 2+x^2≠0 by positivity]
    <;>ring
theorem critical_finite_sigma(G T:ℝ):sigmaQ G (fixedT_h T criticalX) criticalX=T/(8*G):=by
  rw [sigmaQ_fixedT]
  unfold criticalX
  rw [sq_sqrt (by norm_num:0≤(2:ℝ))]
  ring
#print axioms susceptibility_exponent
#print axioms diffusion_exponent
#print axioms critical_finite_sigma
end AdS5CFT4.Gauge.STUCritical
