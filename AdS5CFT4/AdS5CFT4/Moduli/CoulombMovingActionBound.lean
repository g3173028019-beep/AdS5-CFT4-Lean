import AdS5CFT4.Moduli.CoulombMovingEnergy
/-! Exact classical action-like readout J=E/ω for the actual
moving W oscillator. Its change is bounded by actual frequency
variation; no claim that it is a quantum occupation invariant. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingSpectator
open Real Set

def actionReadout(g b u:ℝ)(w v:ℝ→ℝ)(t:ℝ):ℝ:=energy g b u w v t/frequency b u t

theorem action_jet {g b:ℝ}(hg:g≠0)(bp:0<b)(u:ℝ){w v:ℝ→ℝ}{t:ℝ}
    (W:HasDerivAt w (v t) t)(V:HasDerivAt v (-(b^2+u^2*t^2)*w t) t):
    HasDerivAt (actionReadout g b u w v)
      (rate b u t/(g^2*(frequency b u t)^2)*((frequency b u t)^2*(w t)^2-(v t)^2)) t:=by
  have Hp:=frequency_pos bp u t
  have S:(frequency b u t)^2=b^2+u^2*t^2:=sq_sqrt (by positivity)
  apply ((energy_flux g b u W V).fun_div (frequency_jet bp u t) Hp.ne').congr_deriv
  unfold energy rate
  rw [←S]
  field_simp [hg,Hp.ne'] <;>ring

theorem action_derivative_bound {g b:ℝ}(hg:g≠0)(bp:0<b)(u:ℝ){w v:ℝ→ℝ}{t:ℝ}
    (W:HasDerivAt w (v t) t)(V:HasDerivAt v (-(b^2+u^2*t^2)*w t) t):
    |deriv (actionReadout g b u w v) t|≤
      |rate b u t|/frequency b u t*actionReadout g b u w v t:=by
  have Hp:=frequency_pos bp u t
  have S:(frequency b u t)^2=b^2+u^2*t^2:=sq_sqrt (by positivity)
  rw [(action_jet hg bp u W V).deriv,abs_mul,abs_div,
    abs_of_pos (by positivity:0<g^2*(frequency b u t)^2)]
  have Z:|(frequency b u t)^2*(w t)^2-(v t)^2|≤
      (frequency b u t)^2*(w t)^2+(v t)^2:=by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sq_nonneg (frequency b u t)) (sq_nonneg (w t)),sq_nonneg (v t)]
  calc
    _≤(|rate b u t|/(g^2*(frequency b u t)^2))*((frequency b u t)^2*(w t)^2+(v t)^2):=
      mul_le_mul_of_nonneg_left Z (by positivity)
    _=_:=by unfold actionReadout energy;rw [←S];ring

def normalizedEnergy(g b u:ℝ)(w v:ℝ→ℝ)(t:ℝ):ℝ:=energy g b u w v t/(b^2+u^2*t^2)

theorem normalized_jet {g b:ℝ}(hg:g≠0)(bp:0<b)(u:ℝ){w v:ℝ→ℝ}{t:ℝ}
    (W:HasDerivAt w (v t) t)(V:HasDerivAt v (-(b^2+u^2*t^2)*w t) t):
    HasDerivAt (normalizedEnergy g b u w v) (-(2*u^2*t*(v t)^2)/(g^2*(b^2+u^2*t^2)^2)) t:=by
  have M:HasDerivAt (fun s:ℝ=>b^2+u^2*s^2) (2*u^2*t) t:=by
    apply (((hasDerivAt_pow 2 t).const_mul (u^2)).const_add (b^2)).congr_deriv
    ring
  apply ((energy_flux g b u W V).fun_div M (by positivity)).congr_deriv
  unfold energy
  field_simp [hg,(by positivity : b^2+u^2*t^2≠0)] <;>ring

theorem normalized_energy_decrease {g b:ℝ}(hg:g≠0)(bp:0<b)(u:ℝ)(w v:ℝ→ℝ)
    (W:∀t,HasDerivAt w (v t) t)(V:∀t,HasDerivAt v (-(b^2+u^2*t^2)*w t) t):
    AntitoneOn (normalizedEnergy g b u w v) (Ici 0):=by
  have D(t:ℝ):=normalized_jet hg bp u (W t) (V t)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _=>(D t).continuousAt.continuousWithinAt)
    (fun t _=>(D t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [interior_Ici] at ht;rw [(D t).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) ht.le) (sq_nonneg _))) (by positivity)

theorem true_energy_growth_bound {g b:ℝ}(hg:g≠0)(bp:0<b)(u:ℝ)(w v:ℝ→ℝ)
    (W:∀t,HasDerivAt w (v t) t)(V:∀t,HasDerivAt v (-(b^2+u^2*t^2)*w t) t){t:ℝ}(tp:0≤t):
    energy g b u w v 0≤energy g b u w v t ∧
    energy g b u w v t≤((b^2+u^2*t^2)/b^2)*energy g b u w v 0:=by
  refine ⟨(energy_nearest_approach g b u w v W V).2 (by simp) tp tp,?_⟩
  have H:=normalized_energy_decrease hg bp u w v W V (by simp) tp tp
  simp only [normalizedEnergy,zero_pow (by decide:2≠0),mul_zero,add_zero] at H
  apply (div_le_iff₀ (by positivity:b^2+u^2*t^2>0)).mp at H
  convert H using 1 <;>ring

#print axioms action_jet
#print axioms action_derivative_bound
#print axioms true_energy_growth_bound
end AdS5CFT4.Moduli.MovingSpectator
