import AdS5CFT4.Localization.WilsonBoundarySGAsymptote
/-! Independent actual fixed-position limit: the stationary
soliton returns to the identical centered field on both ends
of the scattering process. Divide the literal τ components
by the growing amplitude before taking the limit. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonBoundarySG

def stationaryProfile(s x:ℝ):ℝ:=4*Real.arctan (Real.exp (s*x))

lemma u_inv_in{s:ℝ}(H:s<1)(x:ℝ):
    Tendsto (fun t=>(u s x t)⁻¹) atBot (𝓝 0):=by
  have E:=((Real.tendsto_exp_atBot.const_mul (Real.exp x)).const_mul (1-s))
  simp only [mul_zero] at E
  apply E.congr
  intro t
  unfold u
  rw [inv_div,div_eq_mul_inv,←Real.exp_neg,show -(-x-t)=x+t by ring,Real.exp_add]

lemma w_fixed_in{s:ℝ}(H:s<1)(x:ℝ):Tendsto (w s x) atBot (𝓝 0):=by
  have E:=(Real.tendsto_exp_atBot.const_mul (Real.exp (-x))).div_const (1-s)
  simp only [mul_zero,zero_div] at E
  apply E.congr
  intro t
  unfold w
  rw [Real.exp_add]

lemma normalized_tau{s:ℝ}(H:s<1)(x t:ℝ):
    realPart s x t/u s x t=(u s x t)⁻¹-vv s*w s x t-K s*z s x*(1+w s x t*(u s x t)⁻¹) ∧
    imagPart s x t/u s x t=1+w s x t*(u s x t)⁻¹+z s x*(u s x t)⁻¹-vv s*K s^2*w s x t*z s x:=by
  have U:=u_pos H x t
  constructor
  · unfold realPart r;field_simp [U.ne'] <;> ring
  · unfold imagPart i;field_simp [U.ne'] <;> ring

theorem stationary_in{s:ℝ}(S:0<s)(H:s<1)(x:ℝ):
    Tendsto (field s x) atBot (𝓝 (stationaryProfile s x)):=by
  have U:=u_inv_in H x
  have W:=w_fixed_in H x
  have R: Tendsto (fun t=>realPart s x t/u s x t) atBot (𝓝 (Real.exp (-s*x))):=by
    have J:=(U.sub (W.const_mul (vv s))).sub (((W.mul U).const_add 1).const_mul (K s*z s x))
    simp only [mul_zero,zero_mul,zero_add,sub_zero,zero_sub,mul_one] at J
    rw [zK S H] at J
    simp only [mul_zero,zero_mul,add_zero,mul_one,neg_neg] at J
    apply J.congr
    intro t
    simpa only [zK S H] using ((normalized_tau H x t).1).symm
  have I: Tendsto (fun t=>imagPart s x t/u s x t) atBot (𝓝 1):=by
    have J:=(((W.mul U).const_add 1).add (U.const_mul (z s x))).sub ((W.const_mul (vv s*K s^2)).mul_const (z s x))
    simp only [mul_zero,zero_mul,add_zero,sub_zero] at J
    apply J.congr
    intro t
    exact ((normalized_tau H x t).2).symm
  have E:=(Real.continuous_arctan.continuousAt.tendsto.comp (I.div R (Real.exp_ne_zero _))).const_mul 4
  rw [one_div,←Real.exp_neg,show -(-s*x)=s*x by ring] at E
  apply E.congr
  intro t
  change 4*Real.arctan ((imagPart s x t/u s x t)/(realPart s x t/u s x t))=_
  rw [div_div_div_cancel_right₀ (u_pos H x t).ne']
  rfl

theorem stationary_out{s:ℝ}(S:0<s)(H:s<1)(x:ℝ):
    Tendsto (field s x) atTop (𝓝 (stationaryProfile s x)):=by
  have J:=(stationary_in S H x).comp tendsto_neg_atTop_atBot
  exact J.congr (fun t=>field_reverse s x t)

#print axioms stationary_in
#print axioms stationary_out
end AdS5CFT4.Localization.WilsonBoundarySG
