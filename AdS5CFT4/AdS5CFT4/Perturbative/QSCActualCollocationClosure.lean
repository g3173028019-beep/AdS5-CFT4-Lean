import AdS5CFT4.Perturbative.QSCBuiltAnalyticTrials
import AdS5CFT4.Perturbative.QSCPhysicalSamplingClosure

/-! Actual finite QQ iteration plus the authors'
Chebyshev collocation now have a joint exact closure
criterion. Increasing finite height controls the true
projection uniformly; no unverified transfer error
input remains for these literal approximants.
A zero limiting nonlinear fit cost and compact
Laurent envelope are still necessary inputs. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Filter
open AdS5CFT4.Perturbative.QSC.Gluing
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.finiteUpperF {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(n:ℕ)(q:E × ℝ):ℂ:=
  B.finiteCutQ n false q 0

def BuiltAnalyticTrials.finiteUpperB {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(n:ℕ)(q:E × ℝ):ℂ:=
  B.finiteCutQ n false (q.1,-q.2) 2

theorem BuiltAnalyticTrials.finiteUpperF_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T):
    TendstoUniformlyOn B.finiteUpperF (upperSampleF B.trials) atTop (physicalCutDomain E):=by
  have H:=B.finiteCutQ_uniform false 0
  have J:(fun q:E × ℝ=>B.trials.scaledCutQ false q.1 q.2 0)=upperSampleF B.trials:=by
    funext q
    unfold upperSampleF
    change B.trials.scaledCutQ false q.1 q.2 0=B.trials.cutQ false q.1 (2*T.g q.1*q.2) 0
    rw [B.trials.cutQ_scaled]
  rw [J] at H
  exact H

theorem BuiltAnalyticTrials.finiteUpperB_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T):
    TendstoUniformlyOn B.finiteUpperB (upperSampleB B.trials) atTop (physicalCutDomain E):=by
  have H:=B.finiteCutQ_uniform false 2
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε ε0
  filter_upwards [H ε ε0] with n N q Q
  have Q0:(q.1,-q.2)∈physicalCutDomain E:=⟨mem_univ _,⟨by linarith [Q.2.2],by linarith [Q.2.1]⟩⟩
  have V:=N (q.1,-q.2) Q0
  have A:upperSampleB B.trials q=B.trials.scaledCutQ false q.1 (-q.2) 2:=by
    unfold upperSampleB
    change B.trials.cutQ false q.1 (-(2*T.g q.1*q.2)) 2=_
    rw [show -(2*T.g q.1*q.2)=2*T.g q.1*(-q.2) by ring,B.trials.cutQ_scaled]
  rw [A]
  exact V

def sampleDiscrepancy(F:ℕ→E × ℝ→ℂ)(B:E × ℝ→ℂ)(x:ℕ→E)(n:ℕ):ℝ:=
  Finset.univ.sup' (Finset.univ_nonempty (α:=Fin (n+1)))
    (fun i:Fin (n+1)=>‖F n (x n,cutNode n i)-B (x n,cutNode n i)‖)

theorem sampleDiscrepancy_bound(F:ℕ→E × ℝ→ℂ)(B:E × ℝ→ℂ)(x:ℕ→E)(n:ℕ)(i:Fin (n+1)):
    ‖F n (x n,cutNode n i)-B (x n,cutNode n i)‖≤sampleDiscrepancy F B x n:=by
  unfold sampleDiscrepancy
  exact Finset.le_sup' (fun j:Fin (n+1)=>‖F n (x n,cutNode n j)-B (x n,cutNode n j)‖) (Finset.mem_univ i)

theorem sampleDiscrepancy_tends(F:ℕ→E × ℝ→ℂ)(B:E × ℝ→ℂ)(x:ℕ→E)
    (H:TendstoUniformlyOn F B atTop (physicalCutDomain E)):
    Tendsto (sampleDiscrepancy F B x) atTop (𝓝 0):=by
  rw [Metric.tendstoUniformlyOn_iff] at H
  apply tendsto_order.2
  constructor
  · intro a A
    exact Eventually.of_forall (fun n=>A.trans_le ((norm_nonneg _).trans
      (sampleDiscrepancy_bound F B x n ⟨0,Nat.zero_lt_succ _⟩)))
  · intro a A
    filter_upwards [H a A] with n N
    unfold sampleDiscrepancy
    apply (Finset.sup'_lt_iff _).mpr
    intro i I
    have J:=N (x n,cutNode n i) ⟨mem_univ _,cutNode_mem n i⟩
    rwa [dist_comm,dist_eq_norm] at J

def BuiltAnalyticTrials.collocationV {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(x:ℕ→E)
    (n:ℕ)(i:Fin (n+1)):ℂ:=B.finiteUpperF n (x n,cutNode n i)

def BuiltAnalyticTrials.collocationW {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(x:ℕ→E)
    (n:ℕ)(i:Fin (n+1)):ℂ:=B.finiteUpperB n (x n,cutNode n i)

theorem finite_actual_collocation_exact {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (x:ℕ→E)(α:ℕ→ℂ)(A:∀n,α n≠0)(W:∀n i,B.collocationW x n i≠0)
    (H:Tendsto (fun n=>authorRatioCost (B.collocationV x n) (B.collocationW x n) (α n)) atTop (𝓝 0)):
    ∃p:E,∃a:ℂ,a≠0 ∧ ∀t∈cutInterval (T.g p),
      analyticTrialCutQ (B.trials.trial p) false t 0=a*analyticTrialCutQ (B.trials.trial p) false (-t) 2 ∧
      analyticTrialCutQ (B.trials.trial p) true t 2=a⁻¹*analyticTrialCutQ (B.trials.trial p) true (-t) 0:=by
  let F:=B.finiteUpperF
  let G:=B.finiteUpperB
  let f:=upperSampleF B.trials
  let g:=upperSampleB B.trials
  let δ:ℕ→ℝ:=fun n=>max (sampleDiscrepancy F f x n) (sampleDiscrepancy G g x n)
  have V:Tendsto δ atTop (𝓝 0):=by
    simpa only [max_self] using (sampleDiscrepancy_tends F f x B.finiteUpperF_uniform).max
      (sampleDiscrepancy_tends G g x B.finiteUpperB_uniform)
  exact analytic_sampled_exact B.trials x (B.collocationV x) (B.collocationW x) α A W δ V
    (fun n i=>(sampleDiscrepancy_bound F f x n i).trans (le_max_left _ _))
    (fun n i=>(sampleDiscrepancy_bound G g x n i).trans (le_max_right _ _)) H

#print axioms BuiltAnalyticTrials.finiteUpperF_uniform
#print axioms sampleDiscrepancy_tends
#print axioms finite_actual_collocation_exact
end AdS5CFT4.Perturbative.QSC.MixedQ
