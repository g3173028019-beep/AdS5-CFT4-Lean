import AdS5CFT4.Perturbative.QSCBuiltNormalizedFamily

/-! Actual joint continuity of the exact normalized physical
family on the whole regular upper rapidity domain and both
compact physical cut banks, through its original common seed
transfer and the derived nonzero analytic pair normalization. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem BuiltAnalyticTrials.pairScale_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(i:Fin 4):
    Continuous (fun x:E=>pairColumnScale (T.p x 0) (T.d x) i):=by
  let X:=T.data B.radius B.radiusPos B.radiusLe B.safe
  have leading:Continuous (fun x:E=>kinLeading (T.p x 0) (T.d x)):=by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro j
    exact X.leadingCont a j
  have C:=sympPair_continuous.comp leading
  have P(a j:Fin 4):Continuous (fun x:E=>sympPair (kinLeading (T.p x 0) (T.d x)) a j):=
    (continuous_apply j).comp ((continuous_apply a).comp C)
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact ((P 1 2).inv₀ (fun x=>(B.scaleNonzero x).2)).neg
  · exact (P 0 3).inv₀ (fun x=>(B.scaleNonzero x).1)

theorem BuiltAnalyticTrials.normalized_trial_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T):
    ContinuousOn (fun q : E × ℂ => (B.normalizedTrial q.1).mixed.Q q.2) (paramUpper E):=by
  have A(i j:Fin 4):ContinuousOn (fun q : E × ℂ => (B.trials.trial q.1).mixed.Q q.2 i j) (paramUpper E):=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn B.trials.mixedCont)
  apply continuousOn_pi.2
  intro i
  apply continuousOn_pi.2
  intro j
  have K:ContinuousOn (fun q : E × ℂ => (B.trials.trial q.1).mixed.Q q.2 i j*
      pairColumnScale (T.p q.1 0) (T.d q.1) j) (paramUpper E):=
    (A i j).mul ((B.pairScale_cont j).comp continuous_fst).continuousOn
  exact K.congr (fun q _=>by rw [B.normalizedTrial_actual,pairedQ,mul_diagonal])

def BuiltAnalyticTrials.normalizedScaledCut {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (b:Bool)(x:E)(s:ℝ):Vec4:=
  analyticCutQRaw (T.g x) (T.f x) (B.normalizedTrial x).mixed.Q b (2*T.g x*cutClamp s)

theorem BuiltAnalyticTrials.normalizedScaled_entry {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (b:Bool)(x:E)(s:ℝ)(i:Fin 4):
    B.normalizedScaledCut b x s i=B.trials.scaledCutQ b x s i*pairColumnScale (T.p x 0) (T.d x) i:=by
  unfold BuiltAnalyticTrials.normalizedScaledCut analyticCutQRaw
  rw [B.normalizedTrial_actual,paired_downQ_entry]
  rfl

theorem BuiltAnalyticTrials.normalizedScaled_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(b:Bool):
    Continuous (fun q : E × ℝ => B.normalizedScaledCut b q.1 q.2):=by
  apply continuous_pi
  intro i
  simp_rw [B.normalizedScaled_entry]
  exact (B.trials.scaledCut_entry_cont b i).mul ((B.pairScale_cont i).comp continuous_fst)

#print axioms BuiltAnalyticTrials.normalized_trial_cont
#print axioms BuiltAnalyticTrials.normalizedScaled_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
