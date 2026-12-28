import AdS5CFT4.Localization.OrdinaryLineWeakGradient
/-! Actual selected leading weak RG trajectory for ζ. The one-
loop beta polynomial is the supplied interacting SYM coefficient
(BGT Eq.1.4); we solve this actual truncated evolution, with
both ordered endpoint limits and the gradient response. This
does not extrapolate the truncated beta to arbitrary coupling. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.OrdinaryWeak

def denom(lam A t:ℝ):ℝ:=1+A*exp (2*freeNorm lam*t)
def running(lam A t:ℝ):ℝ:= (sqrt (denom lam A t))⁻¹

theorem denom_pos(lam t:ℝ){A:ℝ}(P:0<A):1<denom lam A t:=by
  unfold denom;linarith [mul_pos P (exp_pos (2*freeNorm lam*t))]
theorem running_sq(lam t:ℝ){A:ℝ}(P:0<A):running lam A t^2=(denom lam A t)⁻¹:=by
  unfold running
  rw [inv_pow,sq_sqrt (by linarith [denom_pos lam t P])]
theorem running_domain(lam t:ℝ){A:ℝ}(P:0<A):0<running lam A t ∧ running lam A t<1:=by
  have D:1<denom lam A t:=denom_pos lam t P
  have E:0<running lam A t:=by unfold running;positivity
  have F:=running_sq lam t P
  have G:(denom lam A t)⁻¹<1:=inv_lt_one_of_one_lt₀ D
  exact ⟨E,by nlinarith [sq_nonneg (running lam A t-1)]⟩

theorem actual_running{lam A:ℝ}(P:0<A)(t:ℝ):
    HasDerivAt (running lam A) (beta lam (running lam A t)) t:=by
  have H:HasDerivAt (fun x:ℝ=>2*freeNorm lam*x) (2*freeNorm lam) t:=by
    simpa using (hasDerivAt_id' t).const_mul (2*freeNorm lam)
  have D:=((H.exp).const_mul A).const_add 1
  have Dpos:0<denom lam A t:=by linarith [denom_pos lam t P]
  have S:=D.sqrt (show (1+A*exp (2*freeNorm lam*t))≠0 from Dpos.ne')
  have SP:0<sqrt (denom lam A t):=sqrt_pos.mpr Dpos
  have J:=S.inv SP.ne'
  have E:sqrt (denom lam A t)^2=denom lam A t:=sq_sqrt Dpos.le
  convert J using 1
  · rfl
  · unfold beta running
    change _ = -((A*(exp (2*freeNorm lam*t)*(2*freeNorm lam)))/(2*sqrt (denom lam A t)))/(sqrt (denom lam A t))^2
    rw [←freeNorm]
    field_simp [SP.ne']
    rw [E,denom]
    ring

theorem ultraviolet{lam A:ℝ}(L:0<lam)(P:0<A):
    Tendsto (running lam A) atTop (𝓝 0):=by
  have c:0<2*freeNorm lam:=by unfold freeNorm;positivity
  have H:Tendsto (fun t:ℝ=>2*freeNorm lam*t) atTop atTop:=(tendsto_const_mul_atTop_of_pos c).2 tendsto_id
  have A0:Tendsto (fun t:ℝ=>exp (2*freeNorm lam*t)) atTop atTop:=tendsto_exp_atTop.comp H
  have T:Tendsto (denom lam A) atTop atTop:=by
    unfold denom
    exact tendsto_atTop_add_const_left _ 1 (A0.const_mul_atTop P)
  unfold running
  exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp T)

theorem infrared{lam A:ℝ}(L:0<lam)(P:0<A):
    Tendsto (running lam A) atBot (𝓝 1):=by
  have c:0<2*freeNorm lam:=by unfold freeNorm;positivity
  have H:Tendsto (fun t:ℝ=>2*freeNorm lam*t) atBot atBot:=(tendsto_const_mul_atBot_of_pos c).2 tendsto_id
  have T:Tendsto (denom lam A) atBot (𝓝 1):=by
    unfold denom
    simpa only [mul_zero,add_zero,Function.comp_apply] using ((tendsto_exp_atBot.comp H).const_mul A).const_add 1
  have S:Tendsto (fun t=>sqrt (denom lam A t)) atBot (𝓝 1):=by
    simpa [Function.comp_def] using (continuous_sqrt.continuousAt (x:=(1:ℝ))).tendsto.comp T
  unfold running
  simpa only [inv_one,Pi.inv_apply] using S.inv₀ (by norm_num)

theorem actual_flow_gradient{lam A:ℝ}(P:0<A)(t:ℝ):
    HasDerivAt (fun x=>weakFreeDifference lam (running lam A x))
      (lam/4*(beta lam (running lam A t))^2) t:=by
  convert (free_gradient lam (running lam A t)).comp t (actual_running P t) using 1 <;>
    first | rfl | ring

theorem actual_flow_increases{lam A:ℝ}(L:0<lam)(P:0<A)(t:ℝ):
    0<deriv (fun x=>weakFreeDifference lam (running lam A x)) t:=by
  rw [(actual_flow_gradient P t).deriv]
  obtain ⟨Z0,Z1⟩:=running_domain lam t P
  have N:beta lam (running lam A t)≠0:=by
    unfold beta
    have F:running lam A t^2-1<0:=by nlinarith
    have C:0<lam/(8*π^2):=by positivity
    exact (mul_neg_of_pos_of_neg (mul_pos C Z0) F).ne
  positivity

theorem actual_drop{lam A:ℝ}(L:0<lam)(P:0<A):
    Tendsto (fun t=>weakFreeDifference lam (running lam A t)) atTop (𝓝 (lam^2/(128*π^2))) ∧
    Tendsto (fun t=>weakFreeDifference lam (running lam A t)) atBot (𝓝 0):=by
  have C:Continuous (weakFreeDifference lam):=by unfold weakFreeDifference;fun_prop
  constructor
  · simpa [Function.comp_def,weakFreeDifference] using (C.continuousAt (x:=(0:ℝ))).tendsto.comp (ultraviolet L P)
  · simpa [Function.comp_def,weakFreeDifference] using (C.continuousAt (x:=(1:ℝ))).tendsto.comp (infrared L P)

#print axioms actual_running
#print axioms actual_flow_increases
#print axioms actual_drop
end AdS5CFT4.Localization.OrdinaryWeak
