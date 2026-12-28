import AdS5CFT4.Perturbative.QSCAnalyticGluePacket
import AdS5CFT4.Perturbative.QSCGluingCompactFamily
import AdS5CFT4.Perturbative.QSCAnalyticLaurentSeries

/-! Infinite-dimensional analytic Laurent families may
be used in the actual compact gluing closure principle.
All true original selected gluing equations and their
complex constant are recovered exactly if the continuum
loss can be driven to zero in that family. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set
open AdS5CFT4.Perturbative.QSC.Gluing

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def ContinuousAnalyticTrials.glueFamily {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T):CutGlueFamily E where
  g:=T.g
  gCont:=T.gCont
  gPos:=T.gPos
  packet:=S.packet
  f1Cont:=S.cutQ_scaled_cont false 0
  b1Cont:=scaled_reflection_cont T.g (fun x t => S.cutQ false x t 2) (S.cutQ_scaled_cont false 2)
  f2Cont:=scaled_reflection_cont T.g (fun x t => S.cutQ true x t 0) (S.cutQ_scaled_cont true 0)
  b2Cont:=S.cutQ_scaled_cont true 2

theorem analytic_exact_selected_glue {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)
    (H:∀ε:ℝ,0<ε  →  ∃x:E,S.glueFamily.minLoss x<ε):
    ∃x:E,∃a:ℂ,a≠0 ∧ ∀t∈cutInterval (T.g x),
      analyticTrialCutQ (S.trial x) false t 0=a*analyticTrialCutQ (S.trial x) false (-t) 2 ∧
      analyticTrialCutQ (S.trial x) true t 2=a⁻¹*analyticTrialCutQ (S.trial x) true (-t) 0:=by
  obtain ⟨x,X⟩:=S.glueFamily.exact_min_zero H
  exact ⟨x,(analytic_packet_exact_zero S x).mp X⟩

theorem infiniteLaurent_actual_family {g d:E  →  ℝ}(G:Continuous g)(D:Continuous d)
    (gp:∀x,0<g x)(dl:∀x,4<d x)(dh:∀x,d x<5)(R:ℝ)(R1:1<R)
    (c:E  →  Fin 4  →  ℕ  →  ℂ)(C:∀a n,Continuous (fun x => c x a n))
    (M:ℕ  →  ℝ)(B:∀x a n,‖c x a n‖≤M n)(S:Summable (fun n => M n*R^n)):
    Nonempty (ContinuousAnalyticTrials (infiniteLaurentFamily g d G D gp dl dh R R1 c C M B S)):=
  analytic_trial_family_exists _

#print axioms analytic_exact_selected_glue
#print axioms infiniteLaurent_actual_family
end AdS5CFT4.Perturbative.QSC.MixedQ
