import AdS5CFT4.Gauge.AxionIRScalar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Actual Euclidean near-horizon period and area of the IR scaling
solution. With the chosen local coordinate normalization, the
positive entropy and anisotropy factors obey exact power laws.
The normalization of the full UV-to-IR interpolation is not
asserted by these exact local scaling equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionIR
open Real Matrix Filter Set
open scoped Topology
theorem actual_horizon_values(h a:ℝ):
    x 0=0 ∧ w h 0=h ∧ n h 0=0 ∧ z a h 0=h*exp (-(φ a h 0)/2):=by
  simp [x,w,n,z]
theorem actual_horizon_jet(h:ℝ):HasDerivAt (n h) (c*h) 0:=by
  have J:=n_jet h 0
  simp [x,w,n] at J
  exact J
def temp(h:ℝ):ℝ:=c*h/(2*π)
theorem temp_pos {h:ℝ}(hh:0<h):0<temp h:=by unfold temp;positivity [cpos,pi_pos]
theorem actual_no_cone {h:ℝ}(hh:0<h)(β:ℝ):
    Tendsto (fun r=>β*n h r/r) (𝓝[>] (0:ℝ)) (𝓝 (β*c*h)):=by
  have J:=(actual_horizon_jet h).tendsto_slope_zero_right
  have Z:n h 0=0:=(actual_horizon_values h 0).2.2.1
  have A:Tendsto (fun r=>n h r/r) (𝓝[>] (0:ℝ)) (𝓝 (c*h)):=by
    simpa [Z,div_eq_mul_inv,mul_comm] using J
  have E:(fun r=>β*n h r/r)=(fun r=>β*(n h r/r)):=funext (fun _=>by ring)
  rw [E,show β*c*h=β*(c*h) by ring]
  exact A.const_mul β
theorem actual_smooth_period {h:ℝ}(hh:0<h)(β:ℝ):
    Tendsto (fun r=>β*n h r/r) (𝓝[>] (0:ℝ)) (𝓝 (2*π))↔β=(temp h)⁻¹:=by
  have J:=actual_no_cone hh β
  constructor
  · intro H
    have E:=tendsto_nhds_unique J H
    unfold temp
    field_simp [hh.ne',cpos.ne',pi_ne_zero] at E ⊢
    linarith
  · intro H
    rw [show 2*π=β*c*h by rw [H];unfold temp;field_simp [hh.ne',cpos.ne',pi_ne_zero] <;>ring]
    exact J
def induced(a h:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=diagonal ![(z a h 0)^2,(w h 0)^2,(w h 0)^2]
def area(a h:ℝ):ℝ:=sqrt (induced a h).det
def entropy(a h G:ℝ):ℝ:=area a h/(4*G)
theorem actual_area {h:ℝ}(hh:0<h)(a:ℝ):area a h=z a h 0*(w h 0)^2:=by
  unfold area induced
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ]
  have E:(z a h 0)^2*((w h 0)^2*(w h 0)^2)=(z a h 0*(w h 0)^2)^2:=by ring
  rw [E,sqrt_sq (by positivity [z_pos hh a (0:ℝ)])]
theorem actual_horizon_dilaton {a h:ℝ}(ha:a≠0)(hh:0<h):
    (exp (φ a h 0))^3=8*h^2/(3*a^2):=by
  have E:3*φ a h 0=log (8/(3*a^2))+2*log h:=by
    unfold φ φ0;rw [(actual_horizon_values h a).2.1];ring
  rw [pow_succ,pow_two,←exp_add,←exp_add,show φ a h 0+φ a h 0+φ a h 0=3*φ a h 0 by ring,E,
    exp_add,exp_log (by positivity),show 2*log h=log h+log h by ring,exp_add,exp_log hh]
  ring
theorem actual_entropy_power {a h G:ℝ}(ha:a≠0)(hh:0<h)(hG:0<G):
    (4*G*entropy a h G)^6=(3*a^2/8)*((2*π/c)*temp h)^16:=by
  have E:((2*π/c)*temp h)^16=h^16:=by unfold temp;field_simp [cpos.ne',pi_ne_zero] <;>ring
  have D:=actual_horizon_dilaton ha hh
  unfold entropy
  rw [show 4*G*(area a h/(4*G))=area a h by field_simp [hG.ne'],E,actual_area hh]
  rcases actual_horizon_values h a with ⟨_,W,_,Z⟩
  rw [W,Z,mul_pow,mul_pow,show (exp (-(φ a h 0)/2))^6=((exp (-(φ a h 0)/2))^2)^3 by ring,
    pow_two (exp (-(φ a h 0)/2)),←exp_add,show -(φ a h 0)/2+ -(φ a h 0)/2= -φ a h 0 by ring,exp_neg,
    inv_pow,D]
  field_simp [hh.ne',ha] <;>ring
def relativeShear(a h:ℝ):ℝ:=(w h 0/z a h 0)^2
/-- Actual local horizon factor controlling η_parallel/s under
the previously verified EH shear Kubo/source prescription. -/
theorem actual_local_shear {a h:ℝ}(ha:a≠0)(hh:0<h):
    relativeShear a h=exp (φ a h 0) ∧
      (relativeShear a h)^3=8*((2*π/c)*temp h)^2/(3*a^2):=by
  have E:relativeShear a h=exp (φ a h 0):=by
    unfold relativeShear z
    have W:=w_pos hh (0:ℝ)
    rw [show w h 0/(w h 0*exp (-(φ a h 0)/2))=(exp (-(φ a h 0)/2))⁻¹ by
        field_simp [W.ne',(exp_pos _).ne'],
      inv_pow,pow_two (exp (-(φ a h 0)/2)),←exp_add,
      show -(φ a h 0)/2+ -(φ a h 0)/2= -φ a h 0 by ring,exp_neg,inv_inv]
  rw [E,actual_horizon_dilaton ha hh]
  constructor
  · rfl
  · unfold temp;field_simp [cpos.ne',pi_ne_zero,ha] <;>ring
#print axioms actual_no_cone
#print axioms actual_smooth_period
#print axioms actual_entropy_power
#print axioms actual_local_shear
end AdS5CFT4.Gauge.AxionIR
