import AdS5CFT4.Perturbative.QSCAnalyticParameterBanks

/-! Actual analytic-family gluing packets. The continuous
extension was made by clamping, and is proven to agree
with both literal continued Q banks at every physical
cut point (including endpoints). Actual nonzero Q_i
and measured minimization therefore still apply. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set
open AdS5CFT4.Perturbative.QSC.Gluing

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem cutClamp_rescaled (g:ℝ)(G:0<g)(t:ℝ)(H:t∈cutInterval g):
    2*g*cutClamp (t/(2*g))=t:=by
  have P:0<2*g:=by positivity
  have A:-1≤t/(2*g):=(le_div_iff₀ P).mpr (by linarith [H.1])
  have B:t/(2*g)≤1:=(div_le_iff₀ P).mpr (by linarith [H.2])
  rw [cutClamp_eq _ A B]
  field_simp [G.ne']

def ContinuousAnalyticTrials.cutQ {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(b:Bool)(x:E)(t:ℝ):Vec4:=
  S.scaledCutQ b x (t/(2*T.g x))

theorem ContinuousAnalyticTrials.cutQ_eq {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(b:Bool)(x:E)
    (t:ℝ)(H:t∈cutInterval (T.g x)):S.cutQ b x t=analyticTrialCutQ (S.trial x) b t:=by
  unfold ContinuousAnalyticTrials.cutQ ContinuousAnalyticTrials.scaledCutQ
  rw [cutClamp_rescaled _ (T.gPos x) t H]

theorem ContinuousAnalyticTrials.cutQ_entry_cont {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)
    (b:Bool)(x:E)(i:Fin 4):Continuous (fun t => S.cutQ b x t i):=by
  let v:ℝ  →  E × ℝ:=fun t => (x,t/(2*T.g x))
  have V:Continuous v:=continuous_const.prodMk (continuous_id.div_const _)
  let f:E × ℝ → ℂ:=fun q=>S.scaledCutQ b q.1 q.2 i
  have C:Continuous f:=S.scaledCut_entry_cont b i
  have A:Continuous (f ∘ v):=C.comp V
  exact A

theorem scale_cancel(g:ℝ)(G:0<g)(s:ℝ):(2*g*s)/(2*g)=s:=by field_simp [G.ne']
theorem ContinuousAnalyticTrials.cutQ_scaled {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)
    (b:Bool)(x:E)(s:ℝ):S.cutQ b x (2*T.g x*s)=S.scaledCutQ b x s:=by
  unfold ContinuousAnalyticTrials.cutQ
  rw [scale_cancel _ (T.gPos x)]

theorem ContinuousAnalyticTrials.cutQ_scaled_cont {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(b:Bool)(i:Fin 4):
    Continuous (fun q:E × ℝ => S.cutQ b q.1 (2*T.g q.1*q.2) i):=by
  have J:(fun q:E × ℝ => S.cutQ b q.1 (2*T.g q.1*q.2) i)=
      (fun q:E × ℝ => S.scaledCutQ b q.1 q.2 i):=by
    funext q
    rw [S.cutQ_scaled]
  rw [J]
  exact S.scaledCut_entry_cont b i

theorem ContinuousAnalyticTrials.cutQ_nonzero {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)
    (x:E)(i:Fin 4):∃t∈cutInterval (T.g x),S.cutQ false x t i≠0:=by
  obtain ⟨t,H,N⟩:=analytic_trial_cut_nonzero (S.trial x) (T.gPos x) (T.dLow x) (T.dHigh x) T.radius T.radiusOne (T.fAnalytic x) i
  have J:t∈cutInterval (T.g x):=⟨by linarith [(abs_lt.mp H).1],(abs_lt.mp H).2.le⟩
  exact ⟨t,J,by rw [S.cutQ_eq false x t J];exact N⟩

def ContinuousAnalyticTrials.packet {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(x:E):CutGluePacket (T.g x) where
  f1:=fun t => S.cutQ false x t 0
  b1:=fun t => S.cutQ false x (-t) 2
  f2:=fun t => S.cutQ true x (-t) 0
  b2:=fun t => S.cutQ true x t 2
  f1_cont:=S.cutQ_entry_cont false x 0
  b1_cont:=(S.cutQ_entry_cont false x 2).comp continuous_neg
  f2_cont:=(S.cutQ_entry_cont true x 0).comp continuous_neg
  b2_cont:=S.cutQ_entry_cont true x 2
  b1_nonzero:=by
    obtain ⟨t,H,N⟩:=S.cutQ_nonzero x 2
    have A:-t∈cutInterval (T.g x):=⟨by linarith [H.2],by linarith [H.1]⟩
    exact ⟨-t,A,by simpa using N⟩
  f1_nonzero:=S.cutQ_nonzero x 0

theorem analytic_packet_exact_zero {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(x:E):
    let A:=S.packet x
    A.loss A.alpha=0↔∃a:ℂ,a≠0 ∧ ∀t∈cutInterval (T.g x),
      analyticTrialCutQ (S.trial x) false t 0=a*analyticTrialCutQ (S.trial x) false (-t) 2 ∧
      analyticTrialCutQ (S.trial x) true t 2=a⁻¹*analyticTrialCutQ (S.trial x) true (-t) 0:=by
  let A:=S.packet x
  have H:=A.exact_loss_zero (T.gPos x)
  change A.loss A.alpha=0↔_
  rw [H]
  constructor <;>rintro ⟨a,N,F⟩ <;>refine ⟨a,N,?_⟩ <;>intro t T0
  · have W:-t∈cutInterval (T.g x):=⟨by linarith [T0.2],by linarith [T0.1]⟩
    have J:=F t T0
    change S.cutQ false x t 0=a*S.cutQ false x (-t) 2 ∧ S.cutQ true x t 2=a⁻¹*S.cutQ true x (-t) 0 at J
    rw [S.cutQ_eq false x t T0,S.cutQ_eq false x (-t) W,S.cutQ_eq true x t T0,S.cutQ_eq true x (-t) W] at J
    exact J
  · have W:-t∈cutInterval (T.g x):=⟨by linarith [T0.2],by linarith [T0.1]⟩
    change S.cutQ false x t 0=a*S.cutQ false x (-t) 2 ∧ S.cutQ true x t 2=a⁻¹*S.cutQ true x (-t) 0
    rw [S.cutQ_eq false x t T0,S.cutQ_eq false x (-t) W,S.cutQ_eq true x t T0,S.cutQ_eq true x (-t) W]
    exact F t T0

#print axioms ContinuousAnalyticTrials.packet
#print axioms analytic_packet_exact_zero
end AdS5CFT4.Perturbative.QSC.MixedQ
