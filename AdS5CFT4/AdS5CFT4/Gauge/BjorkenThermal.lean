import AdS5CFT4.Gauge.BjorkenConstitutive
import AdS5CFT4.Gauge.HYHaackYarom
/-! Classical strong-coupling neutral SYM plasma constitutive input:
ε=3aT⁴, η=aT³/π, λ₁ and τπ independently extracted from the checked
fluid-gravity coefficients. The actual covariant nonlinear Bjorken
equation then gives a genuine temperature row and the equilibrium
entropy-per-rapidity production. This is not a claim of exact QFT
evolution beyond the chosen second-gradient constitutive law. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real
open AdS5CFT4.Gauge.FluidGravity (lambda1 relaxation nonlinear_coefficients)
def energyThermal (a:ℝ) (T:ℝ→ℝ) (τ:ℝ):ℝ:=3*a*(T τ)^4
def etaThermal (a:ℝ) (T:ℝ→ℝ) (τ:ℝ):ℝ:=a*(T τ)^3/Real.pi
def tauThermal (T:ℝ→ℝ) (τ:ℝ):ℝ:=relaxation (T τ)
def lambdaThermal (a:ℝ) (T:ℝ→ℝ) (τ:ℝ):ℝ:=lambda1 (etaThermal a T τ) (T τ)
theorem thermal_relaxation {T:ℝ} (h:0<T):relaxation T=(2-Real.log 2)/(2*Real.pi*T):=by
  unfold relaxation AdS5CFT4.Gauge.FluidGravity.transport
  field_simp [Real.pi_ne_zero,h.ne'] <;>ring
theorem thermal_derivative (a:ℝ) {T:ℝ→ℝ} {τ d:ℝ} (D:HasDerivAt T d τ):
    HasDerivAt (energyThermal a T) (12*a*(T τ)^3*d) τ:=by
  apply ((D.pow 4).const_mul (3*a)).congr_deriv;ring
def temperatureRow (τ T:ℝ):ℝ:=-T/(3*τ)+1/(9*Real.pi*τ^2)+(1-Real.log 2)/(27*Real.pi^2*T*τ^3)
theorem thermal_bjorken_equation {a:ℝ} (ha:0<a) {T:ℝ→ℝ} {X:Point} (h:0<X 0) (hT:0<T (X 0)) {d:ℝ}
    (D:HasDerivAt T d (X 0)):
    (∀ν:Axis,covDivergence (brsssStress (energyThermal a T) (etaThermal a T) (tauThermal T) (lambdaThermal a T)) X ν=0)
       ↔ d=temperatureRow (X 0) (T (X 0)):=by
  rw [bjorken_energy_equation h (thermal_derivative a D)]
  unfold energyThermal etaThermal tauThermal lambdaThermal
  unfold etaThermal
  rw [(nonlinear_coefficients (η:=a*T (X 0)^3/Real.pi) hT).1,thermal_relaxation hT]
  have H:-4*(3*a*T (X 0)^4)/(3*X 0)+4*(a*T (X 0)^3/Real.pi)/(3*(X 0)^2)+
      8*(a*T (X 0)^3/Real.pi*((2-Real.log 2)/(2*Real.pi*T (X 0)))-a*T (X 0)^3/Real.pi/(2*Real.pi*T (X 0)))/(9*(X 0)^3)
      =12*a*T (X 0)^3*temperatureRow (X 0) (T (X 0)):=by
    unfold temperatureRow;field_simp [h.ne',hT.ne',Real.pi_ne_zero] <;>ring
  rw [H]
  constructor
  · intro e;exact mul_left_cancel₀ (show 12*a*T (X 0)^3≠0 by positivity) e
  · intro e;rw [e]
def entropyPerRapidity (a:ℝ) (T:ℝ→ℝ) (τ:ℝ):ℝ:=τ*(4*a*(T τ)^3)
theorem entropy_production {a:ℝ} (ha:0<a) {T:ℝ→ℝ} {τ:ℝ} (h:0<τ) (hT:0<T τ)
    (D:HasDerivAt T (temperatureRow τ (T τ)) τ):
    HasDerivAt (entropyPerRapidity a T)
      (4*a*(T τ)^2/(3*Real.pi*τ)+4*a*(1-Real.log 2)*T τ/(9*Real.pi^2*τ^2)) τ:=by
  apply ((hasDerivAt_id' τ).mul ((D.pow 3).const_mul (4*a))).congr_deriv
  unfold temperatureRow;simp only [Pi.pow_apply,id_eq];field_simp [h.ne',hT.ne',Real.pi_ne_zero] <;>ring
theorem entropy_production_positive {a T τ:ℝ} (ha:0<a) (h:0<τ) (hT:0<T):
    0<4*a*T^2/(3*Real.pi*τ)+4*a*(1-Real.log 2)*T/(9*Real.pi^2*τ^2):=by
  have H:Real.log 2<1:=by
    have L:=Real.log_lt_sub_one_of_pos (show (0:ℝ)<2 by norm_num) (by norm_num)
    norm_num at L;exact L
  positivity [sub_pos.mpr H,Real.pi_pos]
#print axioms thermal_bjorken_equation
#print axioms entropy_production
end AdS5CFT4.Gauge.Bjorken
