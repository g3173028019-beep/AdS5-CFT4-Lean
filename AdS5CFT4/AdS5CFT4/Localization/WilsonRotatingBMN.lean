import AdS5CFT4.Localization.WilsonRotatingLong
import AdS5CFT4.Localization.WilsonOpenDilute
/-! Selected regulated Penrose open-string mode for the rotating
Wilson insertion, hep-th/0604124 Eq.(4.30–4.32). The paper uses
an imposed Dirichlet cutoff on the infinite string, rather than
quantizing its exact AdS asymptotic ends. The actual half-sheet
angular momentum fixes that length asymptotically. The real
Dirichlet profile and weak coefficient are independently checked
against the normalizable finite-chain Neumann cosine sector. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonRotating

def mom(k R:ℝ)(m:ℕ):ℝ:=π*(m:ℝ)/(2*k*R)
def freq(k R:ℝ)(m:ℕ):ℝ:=sqrt (1+mom k R m^2)
def wave(k R:ℝ)(m:ℕ)(t s:ℝ):ℝ:=cos (freq k R m*t)*sin (mom k R m*s)

theorem actual_dirichlet{k R:ℝ}(K:0<k)(W:0<R)(m:ℕ)(t:ℝ):
    wave k R m t 0=0 ∧ wave k R m t (2*k*R)=0:=by
  have H:mom k R m*(2*k*R)=(m:ℝ)*π:=by
    unfold mom
    field_simp [K.ne',W.ne']
    <;>ring
  simp [wave,H,sin_nat_mul_pi]

theorem sinSecond(p A s:ℝ):
    deriv (deriv (fun u:ℝ=>A*sin (p*u))) s= -p^2*(A*sin (p*s)):=by
  have D(u:ℝ):HasDerivAt (fun v:ℝ=>A*sin (p*v)) (A*p*cos (p*u)) u:=by
    convert (((Real.hasDerivAt_sin (p*u)).comp u ((hasDerivAt_id' u).const_mul p)).const_mul A) using 1 <;> first | rfl | ring
  rw [show deriv (fun v:ℝ=>A*sin (p*v))=fun v=>A*p*cos (p*v) from funext (fun v=>(D v).deriv)]
  have H:=(((Real.hasDerivAt_cos (p*s)).comp s ((hasDerivAt_id' s).const_mul p)).const_mul (A*p))
  convert H.deriv using 1 <;> first | rfl | ring
theorem cosSecond(p A s:ℝ):
    deriv (deriv (fun u:ℝ=>A*cos (p*u))) s= -p^2*(A*cos (p*s)):=by
  have D(u:ℝ):HasDerivAt (fun v:ℝ=>A*cos (p*v)) (-A*p*sin (p*u)) u:=by
    convert (((Real.hasDerivAt_cos (p*u)).comp u ((hasDerivAt_id' u).const_mul p)).const_mul A) using 1 <;> first | rfl | ring
  rw [show deriv (fun v:ℝ=>A*cos (p*v))=fun v=> -A*p*sin (p*v) from funext (fun v=>(D v).deriv)]
  have H:=(((Real.hasDerivAt_sin (p*s)).comp s ((hasDerivAt_id' s).const_mul p)).const_mul (-A*p))
  convert H.deriv using 1 <;> first | rfl | ring

theorem actual_wave(k R:ℝ)(m:ℕ)(t s:ℝ):
    deriv (deriv (fun u=>wave k R m u s)) t-
    deriv (deriv (fun v=>wave k R m t v)) s+wave k R m t s=0:=by
  unfold wave
  have E:(fun u:ℝ=>cos (freq k R m*u)*sin (mom k R m*s))=
      fun u=>sin (mom k R m*s)*cos (freq k R m*u):=by funext;ring
  rw [E,cosSecond,sinSecond]
  have F:freq k R m^2=1+mom k R m^2:=by unfold freq;rw [sq_sqrt (by positivity)]
  rw [F];ring

theorem chargeRatio_lim{k lam:ℝ}(K:0<k)(L:0<lam):
    Tendsto (fun R=>chargeJ k lam R/(pref lam*(k*R))) atTop (𝓝 1):=by
  have T:Tendsto (fun R:ℝ=>tanh (k*R)/(k*R)) atTop (𝓝 0):=by
    have E:=tendsto_inv_atTop_zero.comp ((tendsto_const_mul_atTop_of_pos K).2 tendsto_id)
    simpa [div_eq_mul_inv] using (tanh_lim K).mul E
  have H:=T.const_sub 1
  simp only [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R W
  have P:pref lam≠0:=by unfold pref;positivity
  rw [physical_J]
  field_simp [P,K.ne',W.ne']
  <;>ring

theorem true_scaled_momentum{k lam R:ℝ}(K:0<k)(L:0<lam)(W:0<R)(m:ℕ):
    mom k R m^2*chargeJ k lam R^2/lam =
      (m:ℝ)^2/4*(chargeJ k lam R/(pref lam*(k*R)))^2:=by
  unfold mom pref
  field_simp [K.ne',L.ne',W.ne',pi_ne_zero,show sqrt lam≠0 by positivity,sq_sqrt L.le]
  <;>rw [sq_sqrt L.le]
  <;>ring

theorem momentum_lim{k:ℝ}(K:0<k)(m:ℕ):Tendsto (fun R=>mom k R m) atTop (𝓝 0):=by
  have H:Tendsto (fun R:ℝ=>2*k*R) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos (show 0<2*k by positivity)).2 tendsto_id
  unfold mom
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp H).const_mul (π*(m:ℝ))
theorem frequency_lim{k:ℝ}(K:0<k)(m:ℕ):Tendsto (fun R=>freq k R m) atTop (𝓝 1):=by
  unfold freq
  have T:Tendsto (fun R=>1+mom k R m^2) atTop (𝓝 1):=by
    simpa using ((momentum_lim K m).pow 2).const_add 1
  simpa [Function.comp_def] using (continuous_sqrt.continuousAt (x:=(1:ℝ))).tendsto.comp T

theorem actual_scaled_frequency{k lam R:ℝ}(K:0<k)(L:0<lam)(W:0<R)(m:ℕ):
    (freq k R m-1)*chargeJ k lam R^2/lam=
    ((m:ℝ)^2/4*(chargeJ k lam R/(pref lam*(k*R)))^2)/(freq k R m+1):=by
  have F:freq k R m^2=1+mom k R m^2:=by unfold freq;rw [sq_sqrt (by positivity)]
  have P:0<freq k R m+1:=by unfold freq;positivity
  have E:freq k R m-1=mom k R m^2/(freq k R m+1):=by apply (eq_div_iff P.ne').2;nlinarith [F]
  rw [E,show mom k R m^2/(freq k R m+1)*chargeJ k lam R^2/lam=
      (mom k R m^2*chargeJ k lam R^2/lam)/(freq k R m+1) by ring,true_scaled_momentum K L W]

theorem measured_BMN{k lam:ℝ}(K:0<k)(L:0<lam)(m:ℕ):
    Tendsto (fun R:ℝ=>(freq k R m-1)*chargeJ k lam R^2/lam) atTop (𝓝 ((m:ℝ)^2/8)):=by
  have H:=(((chargeRatio_lim K L).pow 2).const_mul ((m:ℝ)^2/4)).div
    ((frequency_lim K m).add_const 1) (by norm_num:1+1≠(0:ℝ))
  have T:Tendsto (fun R:ℝ=>((m:ℝ)^2/4*(chargeJ k lam R/(pref lam*(k*R)))^2)/(freq k R m+1))
      atTop (𝓝 ((m:ℝ)^2/8)):=by convert H using 1 <;> norm_num <;>ring
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R W
  exact (actual_scaled_frequency K L W m).symm

/-- Independent large-length weak chain and regulated bulk
oscillator have the same selected dilute coefficient. -/
theorem weak_bulk_coefficient{k lam:ℝ}(K:0<k)(L:0<lam)(m:ℕ):
    Tendsto (fun n:ℕ=>AdS5CFT4.Localization.WilsonOpen.gaugeScaled (m:ℝ) ((n:ℝ)+1)) atTop
      (𝓝 ((m:ℝ)^2/8)) ∧
    Tendsto (fun R:ℝ=>(freq k R m-1)*chargeJ k lam R^2/lam) atTop (𝓝 ((m:ℝ)^2/8)):=
  ⟨AdS5CFT4.Localization.WilsonOpen.moving_length m,measured_BMN K L m⟩

#print axioms actual_wave
#print axioms measured_BMN
#print axioms weak_bulk_coefficient
end AdS5CFT4.Localization.WilsonRotating
