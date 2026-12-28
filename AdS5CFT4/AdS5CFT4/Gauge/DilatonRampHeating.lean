import AdS5CFT4.Gauge.DilatonRampBoundary
import AdS5CFT4.Gauge.HotShearViscosity
import AdS5CFT4.Moduli.D3ChargedThermo
/-! Canonical scalar momentum and actual horizon flux determine the
leading dissipative energy injection of a homogeneous slow ramp.
Physical inputs: L_5=R+12−(∂φ)^2/2 with 1/(16πG_5),
standard source variation of the regulated on-shell action and
boundary diffeomorphism Ward identity (flat boundary, constant
φ̇, no spatial gradient). Local scalar kinetic counterterm response
proportional to □φ_0 vanishes for this ramp; higher gradients excluded.
The time-evolving H below is the leading adiabatic EFT, not a claim
that a fixed-temperature spacetime with nonzero flux is exact. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatonRamp
open Real Filter
open AdS5CFT4.Gauge AdS5CFT4.Moduli
open scoped Topology
def responseAt(H G ε v r:ℝ):ℝ:=VaidyaKG.momentumR 1 (H^4) r (a H ε v r) (b H ε v r)/(16*π*G)
def expectation(H G ε:ℝ):ℝ:=limUnder atTop (fun r:ℝ=>responseAt H G ε 0 r)
theorem actual_source_response {H G:ℝ}(hp:0<H)(ε v:ℝ):
    Tendsto (responseAt H G ε v) atTop (𝓝 (-ε*H^3/(16*π*G))):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  simp [responseAt,actual_radial_momentum hp rp ε v]
theorem actual_expectation {H G:ℝ}(hp:0<H)(ε:ℝ):
    expectation H G ε= -ε*H^3/(16*π*G):= (actual_source_response (G:=G) hp ε 0).limUnder_eq
def injection(H G ε:ℝ):ℝ:= -ε*expectation H G ε
theorem positive_work {H G:ℝ}(hp:0<H)(gp:0<G)(ε:ℝ):
    injection H G ε=H^3/(16*π*G)*ε^2 ∧ 0 ≤ injection H G ε:=by
  unfold injection
  rw [actual_expectation hp ε]
  refine ⟨by ring,?_⟩
  have E:H^3/(16*π*G)*ε^2= -ε*(-ε*H^3/(16*π*G)):=by ring
  rw [←E]
  positivity
theorem injection_matches_Kubo {H G:ℝ}(hp:0<H)(gp:0<G)(ε:ℝ):
    injection H G ε=HotShear.viscosity 1 H G*ε^2:=by
  rw [(positive_work hp gp ε).1,HotShear.viscosity_value (by norm_num:0<(1:ℝ)) hp gp]
  unfold HotShear.area
  norm_num
def energy(H G:ℝ):ℝ:=3*H^4/(16*π*G)
def entropy(H G:ℝ):ℝ:=H^3/(4*G)
theorem actual_thermo_normalization {H G:ℝ}(hp:0<H):
    energy H G=Charge.energyR 1 G H 0∧entropy H G=Black.horizonEntropy 1 H G:=by
  constructor
  · unfold energy Charge.energyR Charge.horizonM
    ring
  · rw [Black.horizon_entropy_exact (by norm_num:0<(1:ℝ)) hp]
    unfold entropy;ring
theorem actual_heat_balance {H G t h:ℝ}{path:ℝ→ℝ}(hp:0<H)(gp:0<G)(E:path t=H)(D:HasDerivAt path h t)(ε:ℝ):
    deriv (fun s=>energy (path s) G) t=injection H G ε ↔ h=ε^2/12:=by
  have Q:HasDerivAt (fun s=>energy (path s) G) (12*H^3*h/(16*π*G)) t:=by
    unfold energy
    convert ((D.fun_pow 4).const_mul 3).div_const (16*π*G) using 1
    rw [E];ring
  rw [Q.deriv,(positive_work hp gp ε).1]
  have C:16*π*G≠0:=by positivity
  constructor
  · intro F
    field_simp [C] at F
    linarith only [F]
  · rintro rfl
    ring
theorem actual_driven_first_law {H G t h:ℝ}{path:ℝ→ℝ}(hp:0<H)(gp:0<G)(E:path t=H)(D:HasDerivAt path h t)(ε:ℝ)
    (ward:deriv (fun s=>energy (path s) G) t=injection H G ε):
    deriv (fun s=>entropy (path s) G) t=injection H G ε/Black.hawkingT 1 H ∧
    deriv (fun s=>entropy (path s) G) t=H^2*ε^2/(16*G):=by
  have V: h=ε^2/12:=(actual_heat_balance hp gp E D ε).mp ward
  have Q:HasDerivAt (fun s=>entropy (path s) G) (3*H^2*h/(4*G)) t:=by
    unfold entropy
    convert (D.fun_pow 3).div_const (4*G) using 1
    rw [E];ring
  rw [Q.deriv,V,(positive_work hp gp ε).1]
  unfold Black.hawkingT
  constructor <;>field_simp [gp.ne',hp.ne',pi_ne_zero] <;>ring
def drivenH(H ε t:ℝ):ℝ:=H+ε^2*t/12
theorem actual_heated_path {H G ε t:ℝ}(hp:0<H)(gp:0<G)(tp:0≤t):
    0<drivenH H ε t∧
      deriv (fun s=>energy (drivenH H ε s) G) t=injection (drivenH H ε t) G ε∧
      deriv (fun s=>entropy (drivenH H ε s) G) t≥0:=by
  have P:0<drivenH H ε t:=by unfold drivenH;positivity
  have D:HasDerivAt (drivenH H ε) (ε^2/12) t:=by
    unfold drivenH
    convert (((hasDerivAt_id' t).const_mul (ε^2)).div_const 12).const_add H using 1
    norm_num
  have V:deriv (fun s=>energy (drivenH H ε s) G) t=injection (drivenH H ε t) G ε:=
    (actual_heat_balance P gp rfl D ε).mpr rfl
  refine ⟨P,V,?_⟩
  rw [(actual_driven_first_law P gp rfl D ε V).2]
  positivity
#print axioms actual_expectation
#print axioms actual_heat_balance
#print axioms actual_heated_path
end AdS5CFT4.Gauge.DilatonRamp
