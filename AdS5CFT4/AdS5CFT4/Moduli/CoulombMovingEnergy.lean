import AdS5CFT4.Moduli.CoulombMovingAdiabatic
/-! Actual classical energy exchange and symplectic conservation
for the fixed-background time-dependent spectator W oscillator.
These statements concern genuine differentiable real solutions,
not occupation numbers or quantum scattering states. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingSpectator
open Real Set

def energy(g b u:ℝ)(w v:ℝ→ℝ)(t:ℝ):ℝ:=((v t)^2+(b^2+u^2*t^2)*(w t)^2)/g^2

theorem true_energy_eq(g b u:ℝ)(w v:ℝ→ℝ)(t:ℝ):
    v t*(2*v t/g^2)-spectatorLag g b u t (w t:ℂ) (v t:ℂ)=energy g b u w v t:=by
  rw [actual_oscillator_lag,Complex.normSq_ofReal,Complex.normSq_ofReal,energy]
  ring

theorem energy_flux(g b u:ℝ){w v:ℝ→ℝ}{t:ℝ}(W:HasDerivAt w (v t) t)
    (V:HasDerivAt v (-(b^2+u^2*t^2)*w t) t):
    HasDerivAt (energy g b u w v) (2*u^2*t*(w t)^2/g^2) t:=by
  have M:HasDerivAt (fun s:ℝ=>b^2+u^2*s^2) (2*u^2*t) t:=by
    apply (((hasDerivAt_pow 2 t).const_mul (u^2)).const_add (b^2)).congr_deriv
    ring
  unfold energy
  apply (((V.pow 2).fun_add (M.fun_mul (W.pow 2))).div_const (g^2)).congr_deriv
  simp only [Pi.pow_apply]
  ring

theorem energy_nearest_approach(g b u:ℝ)(w v:ℝ→ℝ)
    (W:∀t,HasDerivAt w (v t) t)(V:∀t,HasDerivAt v (-(b^2+u^2*t^2)*w t) t):
    AntitoneOn (energy g b u w v) (Iic 0)∧MonotoneOn (energy g b u w v) (Ici 0):=by
  have D(t:ℝ):HasDerivAt (energy g b u w v) (2*u^2*t*(w t)^2/g^2) t:=energy_flux g b u (W t) (V t)
  have C:Continuous (energy g b u w v):=(show Differentiable ℝ (energy g b u w v) from fun t=>(D t).differentiableAt).continuous
  constructor
  · apply antitoneOn_of_deriv_nonpos (convex_Iic _) C.continuousOn
    · intro t _;exact (D t).differentiableAt.differentiableWithinAt
    · intro t ht;rw [interior_Iic] at ht;rw [(D t).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht.le) (sq_nonneg _)) (sq_nonneg _)
  · apply monotoneOn_of_deriv_nonneg (convex_Ici _) C.continuousOn
    · intro t _;exact (D t).differentiableAt.differentiableWithinAt
    · intro t ht;rw [interior_Ici] at ht;rw [(D t).deriv]
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) ht.le) (sq_nonneg _)) (sq_nonneg _)

def wronskian(w v z q:ℝ→ℝ)(t:ℝ):ℝ:=w t*q t-v t*z t

theorem wronskian_jet(b u:ℝ){w v z q:ℝ→ℝ}{t:ℝ}
    (W:HasDerivAt w (v t) t)(V:HasDerivAt v (-(b^2+u^2*t^2)*w t) t)
    (Z:HasDerivAt z (q t) t)(Q:HasDerivAt q (-(b^2+u^2*t^2)*z t) t):
    HasDerivAt (wronskian w v z q) 0 t:=by
  unfold wronskian
  apply ((W.fun_mul Q).fun_sub (V.fun_mul Z)).congr_deriv
  ring

theorem actual_wronskian_conserved(b u:ℝ)(w v z q:ℝ→ℝ)
    (W:∀t,HasDerivAt w (v t) t)(V:∀t,HasDerivAt v (-(b^2+u^2*t^2)*w t) t)
    (Z:∀t,HasDerivAt z (q t) t)(Q:∀t,HasDerivAt q (-(b^2+u^2*t^2)*z t) t)(t s:ℝ):
    wronskian w v z q t=wronskian w v z q s:=by
  have D(t:ℝ):HasDerivAt (wronskian w v z q) 0 t:=wronskian_jet b u (W t) (V t) (Z t) (Q t)
  exact is_const_of_deriv_eq_zero (fun t=>(D t).differentiableAt) (fun t=>(D t).deriv) t s

#print axioms energy_flux
#print axioms energy_nearest_approach
#print axioms actual_wronskian_conserved
end AdS5CFT4.Moduli.MovingSpectator
