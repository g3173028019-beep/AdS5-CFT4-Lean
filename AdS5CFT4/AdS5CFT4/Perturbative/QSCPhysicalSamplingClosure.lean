import AdS5CFT4.Perturbative.QSCCompactSampling
import AdS5CFT4.Perturbative.QSCAnalyticOneBankCriterion
import AdS5CFT4.Perturbative.QSCAnalyticExactSelection

/-! A genuine convergent sequence of the authors'
growing sampled relative-ratio fits, in the actual
compact analytic Laurent source family, suffices for
the exact selected two-bank continuum gluing. Uniform
approximations to the actual Q samples are explicitly
allowed and controlled. No finite-resolution fit,
or arbitrary unbounded coefficient sequence, suffices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter Set
open AdS5CFT4.Perturbative.QSC.Gluing
open scoped Topology
set_option backward.isDefEq.respectTransparency false

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def upperSampleF {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(q:E×ℝ):ℂ:=
  (S.packet q.1).f1 (2*T.g q.1*q.2)

def upperSampleB {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(q:E×ℝ):ℂ:=
  (S.packet q.1).b1 (2*T.g q.1*q.2)

theorem upperSampleF_cont {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T):Continuous (upperSampleF S):=
  S.glueFamily.f1Cont

theorem upperSampleB_cont {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T):Continuous (upperSampleB S):=
  S.glueFamily.b1Cont

theorem physical_sample_anchor {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(p:E):
    ∃s∈Icc (-1:ℝ) 1,upperSampleB S (p,s)≠0:=by
  obtain ⟨t,H,N⟩:=(S.packet p).b1_nonzero
  let v:=t/(2*T.g p)
  have G:0<2*T.g p:=by linarith [T.gPos p]
  have V:v∈Icc (-1:ℝ) 1:=⟨(le_div_iff₀ G).mpr (by linarith [H.1]),(div_le_iff₀ G).mpr (by linarith [H.2])⟩
  refine ⟨v,V,?_⟩
  unfold upperSampleB
  change (S.packet p).b1 (2*T.g p*v)≠0
  have J:2*T.g p*v=t:=by unfold v;field_simp [(T.gPos p).ne']
  rw [J]
  exact N

theorem exact_from_scaled_upper {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)(p:E)(a:ℂ)
    (H:∀s∈Icc (-1:ℝ) 1,upperSampleF S (p,s)=a*upperSampleB S (p,s)):
    (S.packet p).loss (S.packet p).alpha=0:=by
  apply (analytic_one_bank_exact S p).mpr
  refine ⟨a,?_⟩
  intro t T0
  let v:=t/(2*T.g p)
  have G:0<2*T.g p:=by linarith [T.gPos p]
  have V:v∈Icc (-1:ℝ) 1:=⟨(le_div_iff₀ G).mpr (by linarith [T0.1]),(div_le_iff₀ G).mpr (by linarith [T0.2])⟩
  have J:2*T.g p*v=t:=by unfold v;field_simp [(T.gPos p).ne']
  have A:=H v V
  change (S.packet p).f1 (2*T.g p*v)=a*(S.packet p).b1 (2*T.g p*v) at A
  rw [J] at A
  exact A

theorem analytic_sampled_exact {T:AnalyticTrialFamily E}(S:ContinuousAnalyticTrials T)
    (x:ℕ→E)(v w:∀n:ℕ,Fin (n+1)→ℂ)(α:ℕ→ℂ)
    (V0:∀n,α n≠0)(W0:∀n i,w n i≠0)
    (δ:ℕ→ℝ)(T0:Tendsto δ atTop (𝓝 0))
    (FV:∀n i,‖v n i-upperSampleF S (x n,cutNode n i)‖≤δ n)
    (BW:∀n i,‖w n i-upperSampleB S (x n,cutNode n i)‖≤δ n)
    (Cost:Tendsto (fun n=>authorRatioCost (v n) (w n) (α n)) atTop (𝓝 0)):
    ∃p:E,∃a:ℂ,a≠0 ∧ ∀t∈cutInterval (T.g p),
      analyticTrialCutQ (S.trial p) false t 0=a*analyticTrialCutQ (S.trial p) false (-t) 2 ∧
      analyticTrialCutQ (S.trial p) true t 2=a⁻¹*analyticTrialCutQ (S.trial p) true (-t) 0:=by
  obtain ⟨p,a,H⟩:=compact_sampled_author_ratio (upperSampleF S) (upperSampleB S)
    (upperSampleF_cont S) (upperSampleB_cont S) (physical_sample_anchor S)
    x v w α V0 W0 δ T0 FV BW Cost
  exact ⟨p,(analytic_packet_exact_zero S p).mp (exact_from_scaled_upper S p a H)⟩

#print axioms physical_sample_anchor
#print axioms analytic_sampled_exact
end AdS5CFT4.Perturbative.QSC.MixedQ
