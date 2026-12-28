import AdS5CFT4.Gauge.AxionHeatDC
import AdS5CFT4.Gauge.AxionIRThermal
/-! Independent low-temperature power of the actual local IR
Lifshitz-like black geometry. Donos–Gauntlett arXiv:1406.4742
§4.1.2 predicts κbar~T^(7/3). The exact coefficient below uses
the chosen local time/spatial coordinate normalization, not a
claim about absolute amplitude of the full UV interpolation. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionHeat
open Real AdS5CFT4.Gauge.AxionIR AdS5CFT4.Gauge.MagneticHot

def IRwarp(a h:ℝ):Warp:=⟨n h,z a h,w h⟩
theorem actual_thermal_IR(a h:ℝ):thermalT (IRwarp a h)=temp h:=by
  unfold thermalT kappaH IRwarp temp
  rw [(actual_horizon_jet h).deriv]

theorem actual_entropy_IR {h:ℝ}(hh:0<h)(a G:ℝ):entropyH (IRwarp a h) G=entropy a h G:=by
  unfold entropyH areaH entropy IRwarp
  rw [actual_area hh]

theorem IR_kappa_formula {h:ℝ}(hh:0<h)(a G:ℝ):
    kappaDC (IRwarp a h) (φ a h) a G=4*π*entropy a h G*temp h/(a^2*exp (2*φ a h 0)):=by
  unfold kappaDC
  rw [actual_entropy_IR hh,actual_thermal_IR]

theorem exact_IR_power {a h G:ℝ}(ha:a≠0)(hh:0<h)(Gp:0<G):
    (kappaDC (IRwarp a h) (φ a h) a G)^6=
      (π/G)^6*(3/8)^5*(2*π/c)^8*(temp h)^14/a^2:=by
  have S: (4*G*entropy a h G)^6=(3*a^2/8)*((2*π/c)*temp h)^16:=actual_entropy_power ha hh Gp
  have E:(exp (φ a h 0))^3=8*h^2/(3*a^2):=actual_horizon_dilaton ha hh
  have E12:(exp (2*φ a h 0))^6=(8*h^2/(3*a^2))^4:=by
    rw [show exp (2*φ a h 0)=(exp (φ a h 0))^2 by rw [pow_two,←exp_add];congr 1;ring,
       ←pow_mul,show 2*6=3*4 by decide,pow_mul,E]
  have T:(2*π/c)*temp h=h:=by unfold temp;field_simp [pi_ne_zero,cpos.ne']
  rw [T] at S
  rw [IR_kappa_formula hh,div_pow]
  simp only [mul_pow]
  rw [E12]
  have S0:(entropy a h G)^6=(3*a^2/8)*h^16/(4*G)^6:=by
    apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) Gp.ne'))).mpr
    rw [mul_pow] at S
    rw [mul_pow]
    linear_combination S
  rw [S0]
  unfold temp
  field_simp [ha,hh.ne',Gp.ne',pi_ne_zero,cpos.ne'] <;>ring

#print axioms IR_kappa_formula
#print axioms exact_IR_power
end AdS5CFT4.Gauge.AxionHeat
