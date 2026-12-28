import AdS5CFT4.Localization.WilsonBoundarySGSource
/-! Actual incoming/outgoing comoving profiles of the regular
half-line three-soliton solution, rather than reading the time
delay from a presumed scattering trajectory. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonBoundarySG

def rayValue(s q:ℝ):ℝ:=Real.exp (-q)/(1-s)
def profile(s q:ℝ):ℝ:=4*Real.arctan (rayValue s q)
def center(s:ℝ):ℝ:= -Real.log (1-s)
def speed(s:ℝ):ℝ:=Real.sqrt (vv s)

lemma speed_pos{s:ℝ}(S:0<s)(H:s<1):0<speed s:=Real.sqrt_pos.2 (by unfold vv;nlinarith [mul_pos (sub_pos.2 H) (show 0<1+s by linarith)])
lemma speed_sq{s:ℝ}(S:0<s)(H:s<1):speed s^2=1-s^2:=Real.sq_sqrt (by unfold vv;nlinarith [mul_nonneg (sub_nonneg.2 H.le) (show 0≤1+s by linarith)])
lemma speed_lt{s:ℝ}(S:0<s)(H:s<1):speed s<1:=
  (sq_lt_sq₀ (speed_pos S H).le (by norm_num)).1 (by rw [speed_sq S H];nlinarith [sq_pos_of_pos S])

lemma u_ray(s q t:ℝ):u s (q-t) t=rayValue s q:=by unfold u rayValue;congr 2;ring
lemma w_ray(s q t:ℝ):w s (q-t) t=Real.exp (-q)*Real.exp (2*t)/(1-s):=by
  unfold w
  rw [show -(q-t)+t= -q+2*t by ring,Real.exp_add]
lemma z_ray(s q t:ℝ):z s (q-t)= -Real.exp (-s*q)*Real.exp (s*t)/K s:=by
  unfold z
  rw [show -s*(q-t)= -s*q+s*t by ring,Real.exp_add,neg_mul]
  ring
lemma w_in_limit(s q:ℝ):Tendsto (fun t=>w s (q-t) t) atBot (𝓝 0):=by
  have H:Tendsto (fun t:ℝ=>2*t) atBot atBot:=(tendsto_const_mul_atBot_of_pos (by norm_num:0<(2:ℝ))).2 tendsto_id
  have J:=((Real.tendsto_exp_atBot.comp H).const_mul (Real.exp (-q))).div_const (1-s)
  simp only [mul_zero,zero_div] at J
  apply J.congr
  intro t
  exact (w_ray s q t).symm
lemma z_in_limit{s:ℝ}(S:0<s)(q:ℝ):Tendsto (fun t=>z s (q-t)) atBot (𝓝 0):=by
  have H:Tendsto (fun t:ℝ=>s*t) atBot atBot:=(tendsto_const_mul_atBot_of_pos S).2 tendsto_id
  have J:=((Real.tendsto_exp_atBot.comp H).const_mul (-Real.exp (-s*q))).div_const (K s)
  simp only [mul_zero,zero_div] at J
  apply J.congr
  intro t
  exact (z_ray s q t).symm

lemma incoming_tau{s:ℝ}(S:0<s)(q:ℝ):
    Tendsto (fun t=>realPart s (q-t) t) atBot (𝓝 1) ∧
    Tendsto (fun t=>imagPart s (q-t) t) atBot (𝓝 (rayValue s q)):=by
  have U:Tendsto (fun t=>u s (q-t) t) atBot (𝓝 (rayValue s q)):=by simp_rw [u_ray];exact tendsto_const_nhds
  have W:=w_in_limit s q
  have Z:=z_in_limit S q
  have V:=U.prodMk_nhds (W.prodMk_nhds Z)
  have R:Continuous (fun p:ℝ×ℝ×ℝ=>r s (K s) p.1 p.2.1 p.2.2):=by unfold r;fun_prop
  have I:Continuous (fun p:ℝ×ℝ×ℝ=>i s (K s) p.1 p.2.1 p.2.2):=by unfold i;fun_prop
  have A:=R.continuousAt.tendsto.comp V
  have B:=I.continuousAt.tendsto.comp V
  constructor
  · change Tendsto (fun t=>realPart s (q-t) t) atBot (𝓝 (r s (K s) (rayValue s q) 0 0)) at A
    simpa [r] using A
  · change Tendsto (fun t=>imagPart s (q-t) t) atBot (𝓝 (i s (K s) (rayValue s q) 0 0)) at B
    simpa [i] using B

theorem incoming_profile{s:ℝ}(S:0<s)(q:ℝ):
    Tendsto (fun t=>field s (q-t) t) atBot (𝓝 (profile s q)):=by
  have H:=incoming_tau S q
  have J:=Real.continuous_arctan.continuousAt.tendsto.comp (H.2.div H.1 (by norm_num))
  have K:=J.const_mul 4
  change Tendsto (fun t=>field s (q-t) t) atBot (𝓝 (4*Real.arctan (rayValue s q/1))) at K
  simpa [profile] using K

lemma u_reverse(s x t:ℝ):u s x (-t)=w s x t:=by unfold u w;ring_nf
lemma w_reverse(s x t:ℝ):w s x (-t)=u s x t:=by unfold u w;ring_nf
lemma field_reverse(s x t:ℝ):field s x (-t)=field s x t:=by
  unfold field realPart imagPart
  rw [u_reverse,w_reverse]
  have R:r s (K s) (w s x t) (u s x t) (z s x)=r s (K s) (u s x t) (w s x t) (z s x):=by unfold r;ring
  have I:i s (K s) (w s x t) (u s x t) (z s x)=i s (K s) (u s x t) (w s x t) (z s x):=by unfold i;ring
  rw [R,I]

theorem outgoing_profile{s:ℝ}(S:0<s)(q:ℝ):
    Tendsto (fun t=>field s (q+t) t) atTop (𝓝 (profile s q)):=by
  have H:=(incoming_profile S q).comp tendsto_neg_atTop_atBot
  apply H.congr
  intro t
  change field s (q- -t) (-t)=_
  rw [sub_neg_eq_add,field_reverse]

theorem profile_center{s:ℝ}(H:s<1)(q:ℝ):profile s q=π ↔ q=center s:=by
  have D:0<1-s:=sub_pos.2 H
  unfold profile center rayValue
  constructor
  · intro E
    have J:Real.arctan (Real.exp (-q)/(1-s))=Real.arctan 1:=by rw [Real.arctan_one];linarith
    have F:=Real.arctan_injective J
    have G:Real.exp (-q)=1-s:=by rw [div_eq_iff D.ne'] at F;linarith
    rw [←G,Real.log_exp,neg_neg]
  · intro E
    rw [E,neg_neg,Real.exp_log D,div_self D.ne',Real.arctan_one]
    ring

lemma K_speed_prod{s:ℝ}(S:0<s)(H:s<1):K s*speed s^2=(1-s)^2:=by
  rw [speed_sq S H]
  unfold K
  field_simp [show 1+s≠0 by linarith]
  ring

def delay(s:ℝ):ℝ:=2*s*Real.log (1-s)/speed s
def imageDelay(s:ℝ):ℝ:=2*s*Real.log (speed s)/speed s
def stationaryDelay(s:ℝ):ℝ:=s*Real.log (K s)/speed s

theorem actual_extrapolated_delay{s:ℝ}(S:0<s)(H:s<1):
    -(s/speed s)*center s-(s/speed s)*center s=delay s ∧
    delay s=imageDelay s+stationaryDelay s ∧ delay s<0:=by
  have V:=speed_pos S H
  have D:0<1-s:=sub_pos.2 H
  have J:=congrArg Real.log (K_speed_prod S H)
  rw [Real.log_mul (K_pos S H).ne' (pow_ne_zero _ V.ne'),Real.log_pow,Real.log_pow] at J
  constructor
  · unfold center delay;ring
  constructor
  · unfold delay imageDelay stationaryDelay
    field_simp [V.ne']
    linear_combination -J
  · unfold delay
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (Real.log_neg D (by linarith))) V

#print axioms incoming_profile
#print axioms outgoing_profile
#print axioms profile_center
#print axioms actual_extrapolated_delay
end AdS5CFT4.Localization.WilsonBoundarySG
