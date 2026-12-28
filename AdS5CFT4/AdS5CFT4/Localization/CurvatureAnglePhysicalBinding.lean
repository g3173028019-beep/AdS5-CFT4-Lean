import AdS5CFT4.Localization.CurvatureAngleSourceJets
import AdS5CFT4.Localization.CurvatureNotebookRegMeasure
/-! Exact h=gφ reparametrization of the complete actual
finite-part source on the physical positive-angle domain. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (z w jac circle2)
open AdS5CFT4.Localization.CurvatureTiltKernel (hKernel_scaled_actual)

lemma angular_phase1(g h:ℝ)(G:0<g)(p:Point):
    angE1 h p=eMinus g (h/g) p.1*ePlus g (h/g) p.2:=by
  unfold angE1 angL1 angJy angJx eMinus ePlus
  rw [←Complex.exp_add]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne']
  ring
lemma angular_phase2(g h:ℝ)(G:0<g)(p:Point):
    angE2 h p=ePlus g (h/g) p.1*ePlus g (h/g) p.2:=by
  unfold angE2 angL2 angJy angJx ePlus
  rw [←Complex.exp_add]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne']
  ring
lemma angular_phaseM(g h:ℝ)(G:0<g)(p:Point):
    angEm h p=ePlus g (h/g) p.1*eMinus g (h/g) p.2:=by
  unfold angEm angLm angJy angJx ePlus eMinus
  rw [←Complex.exp_add]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne']
  ring

theorem angular_plus_bind(g h:ℝ)(G:0<g)(H:|h/g|<π)(p:Point):
    aPlus g h p=plusSeparated g (h/g) p:=by
  unfold aPlus angRX angRY angRho
  rw [(actual_angle_ratios g h p G H).1,(actual_angle_ratios g h (swapped p) G H).1,
    (actual_angle_ratios g h p G H).2,angular_phase1 g h G p,angular_phase2 g h G p]
  unfold swapped angBoth angLeft angRight angU angV angJx angJy
  unfold plusSeparated srcA srcB srcC srcD srcE
  dsimp only
  ring

theorem angular_minus_bind(g h:ℝ)(G:0<g)(H:|h/g|<π)(p:Point):
    aMinus g h p=minusSeparated g (h/g) p:=by
  unfold aMinus angRX angRho
  rw [(actual_angle_ratios g h p G H).1,(actual_angle_ratios g h p G H).2,angular_phaseM g h G p]
  unfold minusSeparated srcF srcA angRight angU angV angJy
  ring

theorem angular_zero_bind(g h:ℝ)(G:0<g)(H:|h/g|<π)(p:Point):
    aZero g h p=zeroSeparated g (h/g) p:=by
  unfold aZero angRX angRY angRho
  rw [(actual_angle_ratios g h p G H).1,(actual_angle_ratios g h (swapped p) G H).1,
    (actual_angle_ratios g h p G H).2]
  unfold swapped angBoth angRight angXRight angU angV angJx angJy angX zeroSeparated srcX srcY
  dsimp only
  ring

lemma physicalU_h(g:ℝ)(p:Point):physicalU g p=g*uPoint p:=by unfold physicalU uPoint;ring
theorem actual_angular_density(g h:ℝ)(G:0<g)(H:h≠0)(B:|h/g|≤1)(p:Point):
    angularDensity g h p=regReduced g (h/g) p:=by
  have C:|h/g|<π:=B.trans_lt (by linarith [Real.pi_gt_three])
  unfold angularDensity regReduced coupledMeasure
  rw [angular_plus_bind g h G C p,angular_minus_bind g h G C p,angular_zero_bind g h G C p,
    hKernel_scaled_actual g h uPoint p G H B,hKernel_scaled_actual g h (fun p=>-uPoint p) p G H B]
  dsimp only
  rw [physicalU_h,show g*(-uPoint p)= -(g*uPoint p) by ring]

theorem actual_angular_NB(g φ:ℝ)(G:0<g)(P:0<φ)(P1:φ≤1)(Q:8*g*φ≤1):
    actualNBIntegral g φ=(-I/2)*(g:ℂ)^2*(∫p,angularDensity g (g*φ) p ∂circle2):=by
  have B:φ≤π/2:=by linarith [Real.pi_gt_three]
  rw [actual_regularized_integral g φ G P B Q]
  have N:g*φ≠0:=mul_ne_zero G.ne' P.ne'
  have E:g*φ/g=φ:=by field_simp
  have H:|g*φ/g|≤1:=by rw [E,abs_of_pos P];exact P1
  simp_rw [actual_angular_density g (g*φ) G N H,E]

#print axioms actual_angular_NB
end AdS5CFT4.Localization.CurvatureNotebookBessel
