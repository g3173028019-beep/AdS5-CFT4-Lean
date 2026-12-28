import AdS5CFT4.Perturbative.QSCParameterGluingContinuity
import Mathlib.Topology.Order.Compact

/-! Actual compact parameter selection for the two
continuum Konishi gluing relations. A vanishing sequence
of genuine integrated residuals cannot escape a compact
physical trial family; an exact selected Q state then
exists. This is a sufficient closure criterion, not a
claim that published numerical fits already satisfy it. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Polynomial
open AdS5CFT4.Perturbative.QSC.Gluing

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem ContinuousPhysicalTrials.min_attained {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)
    (N:Nonempty E):
    ∃x:E,∀y:E,S.minLoss x≤S.minLoss y:=by
  have U:(Set.univ:Set E).Nonempty:=by obtain ⟨x⟩:=N;exact ⟨x,Set.mem_univ _⟩
  obtain ⟨x,_,H⟩:=isCompact_univ.exists_isMinOn U S.minLossCont.continuousOn
  exact ⟨x,fun y => H (Set.mem_univ y)⟩

theorem ContinuousPhysicalTrials.exact_min_zero {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)
    (H:∀ε:ℝ,0<ε  →  ∃x:E,S.minLoss x<ε):∃x:E,S.minLoss x=0:=by
  obtain ⟨x0,_⟩:=H 1 zero_lt_one
  obtain ⟨x,M⟩:=S.min_attained ⟨x0⟩
  refine ⟨x,le_antisymm ?_ (S.minLossNonneg x)⟩
  by_contra! L
  obtain ⟨y,Y⟩:=H (S.minLoss x) L
  exact (not_lt_of_ge (M y)) Y

theorem ContinuousPhysicalTrials.exact_selected_glue {T:KonishiTrialFamily E}(S:ContinuousPhysicalTrials T)
    (H:∀ε:ℝ,0<ε  →  ∃x:E,S.minLoss x<ε):
    ∃x:E,∃a:ℂ,a≠0 ∧ ∀t∈cutInterval (T.g x),
      trialCutQ (S.trial x) false t 0=a*trialCutQ (S.trial x) false (-t) 2 ∧
      trialCutQ (S.trial x) true t 2=a⁻¹*trialCutQ (S.trial x) true (-t) 0:=by
  obtain ⟨x,X⟩:=S.exact_min_zero H
  exact ⟨x,(actual_physical_glue_zero (S.trial x) (T.gPos x) (T.dLow x) (T.dHigh x)).mp X⟩

def boundedTrialPolynomial(n:ℕ)(c:Fin n → ℂ):Polynomial ℂ:=
  ∑j:Fin n,Polynomial.C (c j)*Polynomial.X^(j:ℕ)

theorem bounded_trial_eval(n:ℕ)(c:Fin n → ℂ)(w:ℂ):
    (boundedTrialPolynomial n c).eval w=∑j:Fin n,c j*w^(j:ℕ):=by
  simp [boundedTrialPolynomial,Polynomial.eval_finsetSum]

theorem bounded_trial_eval_cont(n:ℕ)(c:E → Fin 4 → Fin n → ℂ)(C:∀a j,Continuous (fun x => c x a j))(a:Fin 4):
    Continuous (fun q:E × ℂ => (boundedTrialPolynomial n (c q.1 a)).eval q.2):=by
  simp_rw [bounded_trial_eval]
  exact continuous_finsetSum _ (fun j _ => ((C a j).comp continuous_fst).mul (continuous_snd.pow _))

def fixedDegreeTrialFamily(n:ℕ)(g d:E  →  ℝ)(G:Continuous g)(D:Continuous d)
    (gp:∀x,0<g x)(dl:∀x,4<d x)(dh:∀x,d x<5)
    (c:E  →  Fin 4  →  Fin n  →  ℂ)(C:∀a j,Continuous (fun x => c x a j)):KonishiTrialFamily E where
  g:=g
  d:=d
  gCont:=G
  dCont:=D
  gPos:=gp
  dLow:=dl
  dHigh:=dh
  c:=fun x a => boundedTrialPolynomial n (c x a)
  evalCont:=bounded_trial_eval_cont n c C

#print axioms ContinuousPhysicalTrials.exact_selected_glue
#print axioms bounded_trial_eval_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
