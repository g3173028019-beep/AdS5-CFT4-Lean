import AdS5CFT4.Gauge.SphericalBoltUV
import AdS5CFT4.Gauge.SphericalBoltEinstein
import AdS5CFT4.Moduli.D3PhaseBoundary
/-! Independent physical energy charge and area leave distinguish
the smooth bolt turning direction from a pure boundary-trivial
coordinate change. The reduced fixed-β thermodynamic functional
is the conical-family expression βE−S, not a proof of the
complete Euclidean Hessian or TT Lichnerowicz spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalBolt
open Real Filter Set
open AdS5CFT4.Moduli.Global (F mass excessEnergy areaEntropy excess_energy_eq horizon_entropy temperature)
open AdS5CFT4.Moduli.Black.Ix
open scoped Topology
def massD(L h:ℝ):ℝ:=2*h+4*h^3/L^2
theorem actual_mass_jet(L h:ℝ):HasDerivAt (mass L) (massD L h) h:=by
  unfold mass massD
  have J:=((hasDerivAt_id' h).pow 2)
  apply (J.mul ((J.div_const (L^2)).const_add 1)).congr_deriv
  simp;ring
theorem actual_energy_jet {L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h):
    HasDerivAt (excessEnergy L G) (3*Real.pi*massD L h/(8*G)) h:=by
  have E:(excessEnergy L G)=ᶠ[𝓝 h](fun t=>3*Real.pi*mass L t/(8*G)):=by
    filter_upwards [eventually_gt_nhds hp] with t ht
    exact excess_energy_eq lp gp ht
  exact ((((actual_mass_jet L h).const_mul (3*Real.pi)).div_const (8*G))).congr_of_eventuallyEq E
theorem actual_area_jet {G h:ℝ}(hp:0<h):
    HasDerivAt (areaEntropy G) (3*Real.pi^2*h^2/(2*G)) h:=by
  have E:(areaEntropy G)=ᶠ[𝓝 h](fun t=>Real.pi^2*t^3/(2*G)):=by
    filter_upwards [eventually_gt_nhds hp] with t ht
    exact horizon_entropy ht G
  have J:HasDerivAt (fun t:ℝ=>Real.pi^2*t^3/(2*G)) (3*Real.pi^2*h^2/(2*G)) h:=by
    apply ((((hasDerivAt_id' h).pow 3).const_mul (Real.pi^2)).div_const (2*G)).congr_deriv
    simp;ring
  exact J.congr_of_eventuallyEq E
theorem actual_turning_energy {L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(C:L^2=2*h^2):
    deriv (excessEnergy L G) h=3*Real.pi*h/(2*G)∧0<deriv (excessEnergy L G) h:=by
  have E:(massD L h)=4*h:=by unfold massD;rw [C];field_simp;ring
  rw [(actual_energy_jet lp gp hp).deriv,E]
  constructor
  · ring
  · positivity
def fixedRadiusSource(L h z:ℝ):ℝ:=(1+L^2*z^2-L^2*mass L h*z^4)/(kappa L h)^2
theorem actual_fixed_radius_source {L h z:ℝ}(lp:0<L)(hp:0<h)(zp:0<z):
    L^2*z^2*F L (mass L h) (1/z)/(kappa L h)^2=fixedRadiusSource L h z:=by
  unfold F fixedRadiusSource
  field_simp [lp.ne',zp.ne',(kappa_pos lp hp).ne'];ring
theorem actual_normalizable_energy_jet {L h:ℝ}(lp:0<L)(hp:0<h)(C:L^2=2*h^2)(z:ℝ):
    HasDerivAt (fun t=>fixedRadiusSource L t z) (-L^2*massD L h*z^4/(kappa L h)^2) h:=by
  unfold fixedRadiusSource
  apply (((hasDerivAt_const h (1+L^2*z^2)).sub (((actual_mass_jet L h).const_mul (L^2)).mul_const (z^4))).div
    ((actual_turning_kappa lp hp C).pow 2) (pow_ne_zero _ (kappa_pos lp hp).ne')).congr_deriv
  simp;field_simp [(kappa_pos lp hp).ne'] <;>ring
def fixedAction(L G β h:ℝ):ℝ:=β*excessEnergy L G h-areaEntropy G h
def actionD(L G β h:ℝ):ℝ:=β*3*Real.pi*massD L h/(8*G)-3*Real.pi^2*h^2/(2*G)
def actionDD(L G β h:ℝ):ℝ:=β*3*Real.pi*(2+12*h^2/L^2)/(8*G)-3*Real.pi^2*h/G
theorem fixed_action_jet {L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h)(β:ℝ):
    HasDerivAt (fixedAction L G β) (actionD L G β h) h:=by
  apply (((actual_energy_jet lp gp hp).const_mul β).sub (actual_area_jet (G:=G) hp)).congr_deriv
  unfold actionD;ring
theorem actionD_jet(L G β h:ℝ):
    HasDerivAt (actionD L G β) (actionDD L G β h) h:=by
  unfold actionD actionDD massD
  have J:=((hasDerivAt_id' h).const_mul 2).add ((((hasDerivAt_id' h).pow 3).const_mul 4).div_const (L^2))
  have K:=((((hasDerivAt_id' h).pow 2).const_mul (3*Real.pi^2)).div_const (2*G))
  apply (((J.const_mul (β*3*Real.pi)).div_const (8*G)).sub K).congr_deriv
  simp;ring
theorem actual_fixed_action_hessian {L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h):
    deriv (fixedAction L G (beta L h)) h=0 ∧
    deriv (fun t=>deriv (fixedAction L G (beta L h)) t) h=
    3*Real.pi^2*h*(2*h^2-L^2)/(2*G*(L^2+2*h^2)):=by
  have E:(fun t=>deriv (fixedAction L G (beta L h)) t)=ᶠ[𝓝 h](actionD L G (beta L h)):=by
    filter_upwards [eventually_gt_nhds hp] with t ht
    exact (fixed_action_jet lp gp ht (beta L h)).deriv
  rw [(fixed_action_jet lp gp hp (beta L h)).deriv,E.deriv_eq,(actionD_jet L G (beta L h) h).deriv]
  unfold actionD actionDD beta massD
  rw [actual_kappa lp hp]
  unfold D
  constructor <;>field_simp [lp.ne',hp.ne',gp.ne',show L^2+2*h^2≠0 by positivity] <;>ring
theorem actual_fixed_action_sign {L G h:ℝ}(lp:0<L)(gp:0<G)(hp:0<h):
    let J:=deriv (fun t=>deriv (fixedAction L G (beta L h)) t) h
    (J<0 ↔ 2*h^2<L^2) ∧ (J=0 ↔ 2*h^2=L^2) ∧ (0<J ↔ L^2<2*h^2):=by
  dsimp only
  rw [(actual_fixed_action_hessian lp gp hp).2]
  have E:3*Real.pi^2*h*(2*h^2-L^2)/(2*G*(L^2+2*h^2))=
      (3*Real.pi^2*h/(2*G*(L^2+2*h^2)))*(2*h^2-L^2):=by ring
  rw [E]
  have P:0<3*Real.pi^2*h/(2*G*(L^2+2*h^2)):=by positivity
  have Neg:(3*Real.pi^2*h/(2*G*(L^2+2*h^2)))*(2*h^2-L^2)<0↔2*h^2-L^2<0:=by
    constructor
    · intro E
      by_contra! N
      exact (not_lt_of_ge (mul_nonneg P.le N)) E
    · exact mul_neg_of_pos_of_neg P
  rw [Neg,mul_eq_zero,or_iff_right P.ne',mul_pos_iff_of_pos_left P,sub_neg,sub_eq_zero,sub_pos]
  simp
#print axioms actual_turning_energy
#print axioms actual_normalizable_energy_jet
#print axioms actual_fixed_action_sign
end AdS5CFT4.Gauge.SphericalBolt
