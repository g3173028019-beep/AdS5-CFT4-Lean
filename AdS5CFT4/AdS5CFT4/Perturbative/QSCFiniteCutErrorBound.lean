import AdS5CFT4.Perturbative.QSCActualTransferTailBound
import AdS5CFT4.Perturbative.QSCBuiltAnalyticTrials

/-! Actual finite-cutoff error bound for the physical
QSC cut projections. It quantifies the true uniform
transfer convergence with the original finite lift,
actual seed and analytic source cap. This is a rigorous
a posteriori error expression, not an interval
certificate for the numerical regression yet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter Set
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.cutPrefix {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(q:E × ℝ):Mat4:=
  zChain (T.P q.1) (T.R q.1) (physicalHalfMap T q).2 B.sampleHeight

def BuiltAnalyticTrials.cutHighSeed {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(q:E × ℝ):Mat4:=
  (B.built.seed.at q.1).full (rising (physicalHalfMap T q).2 B.sampleHeight)

theorem BuiltAnalyticTrials.finiteMatrix_error {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (n:ℕ)(q:E × ℝ):
    ‖B.finiteMatrix n q-(B.trials.trial q.1).mixed.Q (physicalHalfMap T q).2‖≤
      ‖B.cutPrefix q‖*‖B.cutHighSeed q‖*actualTailRate B.built.bounds.cap ((B.sampleHeight:ℝ)+1/2) n:=by
  let z:=(physicalHalfMap T q).2
  let m:=B.sampleHeight
  let w:=rising z m
  let A:=B.upperData
  let S:=B.built.seed.at q.1
  let C:=B.built.bounds.allBounds q.1
  have U:Above B.built.height w:=B.sampleHeight_spec q
  have H:High C.radius w:=by
    change High (B.built.bounds.allBounds q.1).radius w
    rw [B.built.bounds.radiusEq]
    exact B.built.high w U
  have V:=finite_actual_high_error S C (T.dLow q.1) (T.dHigh q.1) (A.nullReduced q.1) w H n
  have K:zChain (T.P q.1) (T.R q.1) w n=
      zChain (physicalPChart ((A.at q.1).reducedP)) (physicalRChart ((A.at q.1).reducedR)) w n:=
    chart_chain_actual (A.at q.1) w (B.built.asym w U) n
  have E0:(B.trials.trial q.1).mixed.Q z=B.cutPrefix q*S.highQ w:=by
    have J:=(extend_at_any_height (T.P q.1) (T.R q.1) S.highQ B.built.height (B.built.forward q.1) z m U)
    exact (B.built.literal q.1 z).trans J
  have E1:B.finiteMatrix n q=B.cutPrefix q*(zChain (T.P q.1) (T.R q.1) w n*S.full (rising w n)):=by
    unfold BuiltAnalyticTrials.finiteMatrix BuiltAnalyticTrials.cutPrefix
    change zChain (T.P q.1) (T.R q.1) z (m+n)*S.full (rising z (m+n))=_
    rw [zChain_append,rising_add,Matrix.mul_assoc]
  rw [E0,E1,←mul_sub]
  have I0:w.im=(m:ℝ)+1/2:=by unfold w z;rw [rising_im,physicalHalfMap_im];ring
  have C0:C.cap=B.built.bounds.cap:=B.built.bounds.capEq q.1
  calc
    _≤‖B.cutPrefix q‖*‖zChain (T.P q.1) (T.R q.1) w n*S.full (rising w n)-S.highQ w‖:=norm_mul_le _ _
    _≤‖B.cutPrefix q‖*(‖S.full w‖*actualTailRate C.cap w.im n):=mul_le_mul_of_nonneg_left (by rw [K];exact V) (norm_nonneg _)
    _=_:=by rw [I0,C0];unfold BuiltAnalyticTrials.cutHighSeed;change _ = _;ring

theorem BuiltAnalyticTrials.finiteCutQ_error {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (n:ℕ)(b:Bool)(q:E × ℝ)(i:Fin 4):
    ‖B.finiteCutQ n b q i-B.trials.scaledCutQ b q.1 q.2 i‖≤
      4*‖chiAction (analyticBankP (T.g q.1) (T.f q.1) b (2*T.g q.1*cutClamp q.2))‖*
        (‖B.cutPrefix q‖*‖B.cutHighSeed q‖*actualTailRate B.built.bounds.cap ((B.sampleHeight:ℝ)+1/2) n):=by
  let R:=chiAction (analyticBankP (T.g q.1) (T.f q.1) b (2*T.g q.1*cutClamp q.2))
  let M:=(B.trials.trial q.1).mixed.Q (physicalHalfMap T q).2
  change ‖downQ R (B.finiteMatrix n q) i-downQ R M i‖≤_
  exact (downQ_diff_bound R _ _ i).trans (mul_le_mul_of_nonneg_left (B.finiteMatrix_error n q) (by positivity))

#print axioms BuiltAnalyticTrials.finiteMatrix_error
#print axioms BuiltAnalyticTrials.finiteCutQ_error
end AdS5CFT4.Perturbative.QSC.MixedQ
