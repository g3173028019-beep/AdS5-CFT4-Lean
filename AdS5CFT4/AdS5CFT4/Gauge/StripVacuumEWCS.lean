import AdS5CFT4.Gauge.StripVacuumCrosscut
import AdS5CFT4.Gauge.StripVacuumMutual
/-! Connected-wedge vertical cross-section and its calibration
bound on actual transverse-invariant lifted curves. For the two
geometric RT candidates the selected cross-section switches to zero
on the disconnected side. The assignment S_R=2 E_W is an extra
semiclassical reflected-entropy dictionary, not proved here. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set Filter MeasureTheory
open scoped Interval Topology
def crossGeom (L a b:ℝ):ℝ:=∫z in a..b,curveDensity L z 0 1
def connectedEW (L G ℓ d:ℝ):ℝ:=crossGeom L (turningRadius d) (turningRadius (2*ℓ+d))/(4*G)
theorem true_turn_order {ℓ d:ℝ}(wp:0<ℓ):
    turningRadius d<turningRadius (2*ℓ+d):=by
  unfold turningRadius
  exact div_lt_div_of_pos_right (by linarith) (by positivity [width_positive])
theorem connected_cross_area {L G ℓ d:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d):
    connectedEW L G ℓ d=L^3*widthConst^2/(2*G)*(1/d^2-1/(2*ℓ+d)^2):=by
  unfold connectedEW crossGeom
  rw [centered_cut lp (true_radius_pos dp) (true_turn_order (d:=d) wp).le]
  unfold turningRadius
  field_simp [gp.ne',dp.ne',width_positive.ne',(show 0<2*ℓ+d by positivity).ne'] <;>ring
theorem connected_cross_pos {L G ℓ d:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d):
    0<connectedEW L G ℓ d:=by
  rw [connected_cross_area lp gp wp dp]
  have A:d^2<(2*ℓ+d)^2:=(sq_lt_sq₀ dp.le (by positivity)).mpr (by linarith)
  have B:1/(2*ℓ+d)^2<1/d^2:=one_div_lt_one_div_of_lt (by positivity) A
  exact mul_pos (by positivity [width_positive]) (sub_pos.mpr B)
theorem actual_crosscut_minimal {L G ℓ d a b:ℝ}{S T DS DT:ℝ→ℝ}
    (lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d)(ab:a≤b)
    (sA:S a=turningRadius d)(sB:S b=turningRadius (2*ℓ+d))
    (sp:∀q∈Icc a b,0<S q)(ht:∀q∈Icc a b,T q∈Ioo (0:ℝ) 1)
    (H:∀q∈Ioo a b,HasDerivAt S (DS q) q)
    (CS:ContinuousOn S (Icc a b))(CDS:ContinuousOn DS (Icc a b))
    (I:IntervalIntegrable (crosscutDensity L S T DS DT) volume a b):
    connectedEW L G ℓ d≤(∫q in a..b,crosscutDensity L S T DS DT q)/(4*G):=by
  have E:=integrated_crosscut lp ab sp ht H CS CDS I
  rw [sA,sB] at E
  unfold connectedEW crossGeom
  rw [centered_cut lp (true_radius_pos dp) (true_turn_order (d:=d) wp).le]
  exact div_le_div_of_nonneg_right E (by positivity)
def selectedEW (L G ℓ d:ℝ):ℝ:=
  if d<(sqrt 3-1)*ℓ then connectedEW L G ℓ d else 0
theorem selected_cross_nonzero {L G ℓ d:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ)(dp:0<d):
    0<selectedEW L G ℓ d ↔ 0<mutualCandidate L G ℓ d:=by
  rw [mutual_transition lp gp wp dp]
  unfold selectedEW
  split_ifs with H
  · simp [H,connected_cross_pos lp gp wp dp]
  · simp [H]
theorem transition_jump {L G ℓ:ℝ}(lp:0<L)(gp:0<G)(wp:0<ℓ):
    let d:=(sqrt 3-1)*ℓ
    connectedEW L G ℓ d>0 ∧ selectedEW L G ℓ d=0 ∧ mutualCandidate L G ℓ d=0:=by
  intro d
  have S:sqrt (3:ℝ)>1:=by
    have A:=sq_sqrt (by norm_num :0≤(3:ℝ))
    nlinarith [sqrt_nonneg (3:ℝ)]
  have D:0<d:=by unfold d;exact mul_pos (sub_pos.mpr S) wp
  refine ⟨connected_cross_pos lp gp wp D,?_,(zero_mutual lp gp wp D).mpr le_rfl⟩
  simp [selectedEW,d]
#print axioms connected_cross_area
#print axioms actual_crosscut_minimal
#print axioms transition_jump
end AdS5CFT4.Gauge.StripVacuum
