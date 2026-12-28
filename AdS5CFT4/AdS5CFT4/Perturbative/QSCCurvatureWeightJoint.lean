import AdS5CFT4.Perturbative.QSCCurvatureRegularContinuity

noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Complex Real Set Filter MeasureTheory
open scoped Topology
abbrev Chart:=ℝ×(ℝ×ℝ)
def leftCoord(z:Chart):ℝ×ℝ:=(z.1,z.2.1)
def rightCoord(z:Chart):ℝ×ℝ:=(z.1,z.2.2)
def leftH:Chart→ℂ:=(fun q:ℝ×ℝ=>h q.1 q.2) ∘ leftCoord
def rightH:Chart→ℂ:=(fun q:ℝ×ℝ=>h q.1 q.2) ∘ rightCoord
def leftZ:Chart→ℂ:=circle ∘ (Prod.fst ∘ Prod.snd)
def rightZ:Chart→ℂ:=circle ∘ (Prod.snd ∘ Prod.snd)
def ratioT:Chart→ℂ:=tRatio ∘ Prod.fst
def ratioS:Chart→ℂ:=sRatio ∘ Prod.fst

theorem leftCoord_cont:Continuous leftCoord:=continuous_fst.prodMk (continuous_fst.comp continuous_snd)
theorem rightCoord_cont:Continuous rightCoord:=continuous_fst.prodMk (continuous_snd.comp continuous_snd)
theorem leftH_cont:Continuous leftH:=by unfold leftH;exact h_joint_continuous.comp leftCoord_cont
theorem rightH_cont:Continuous rightH:=by unfold rightH;exact h_joint_continuous.comp rightCoord_cont
theorem leftZ_cont:Continuous leftZ:=circle_cont.comp (continuous_fst.comp continuous_snd)
theorem rightZ_cont:Continuous rightZ:=circle_cont.comp (continuous_snd.comp continuous_snd)
theorem ratioT_cont:Continuous ratioT:=t_continuous.comp continuous_fst
theorem ratioS_cont:Continuous ratioS:=s_continuous.comp continuous_fst

theorem actual_weight_joint:Continuous (fun z:Chart=>angularWeight z.1 z.2):=by
  change Continuous (fun z:Chart=>regular (ratioT z) (ratioS z) (leftH z) (rightH z) (leftZ z) (rightZ z))
  exact regular_cont ratioT_cont ratioS_cont leftH_cont rightH_cont leftZ_cont rightZ_cont
    (fun z=>Complex.exp_ne_zero _) (fun z=>Complex.exp_ne_zero _)

#print axioms actual_weight_joint
end AdS5CFT4.Perturbative.QSC.Curvature
