import AdS5CFT4.Perturbative.QSCOmegaPhysicalJointBanks
import AdS5CFT4.Perturbative.QSCBuiltAnalyticTrials

/-! Actual compact analytic Laurent families in the physical
4<Δ<5 window. Retain the literal common seed/height witness;
its original symplectic pairing is known from its true
large-u normalization, so the entire family admits the
same explicit normalized physical column gauge, not unrelated
pointwise choices of a normalized solution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter
open scoped Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem BuiltAnalyticTrials.original_pair {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(x:E)(z:ℂ):
    sympPair ((B.trials.trial x).mixed.Q z)=physicalPair (T.p x 0) (T.d x):=by
  change sympPair ((B.built.family.sol x).Q z)=_
  rw [B.built.literal]
  exact extended_pair_exact (B.built.seed.at x) (B.built.bounds.allBounds x)
    (T.dLow x) (T.dHigh x) rfl (T.P x) B.built.height
    (fun u U=>by rw [B.built.bounds.radiusEq x];exact B.built.high u U)
    (B.built.forward x) z

def BuiltAnalyticTrials.normalizedTrial {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(x:E):
    NormalizedPhysicalTrial (T.g x) (T.d x) (T.f x):=by
  let U:=B.trials.trial x
  let Q:ℂ→Mat4:=fun z=>pairedQ (T.p x 0) (T.d x) (U.mixed.Q z)
  have Pair(z:ℂ)(Z:0<z.im):sympPair (U.mixed.Q z)=physicalPair (U.data.reducedP 0) (T.d x):=
    B.original_pair x z
  have PN(z:ℂ)(Z:0<z.im):sympPair (Q z)= -physicalChi:=
    pairedQ_normalized _ _ _ (U.mixed.actual_nonsingular (T.dLow x) (T.dHigh x) z Z) (Pair z Z)
  have MR(z:ℂ)(Z:0<z.im):MatrixDiffAt Q z:=
    matrixDiff_mul _ _ z (U.mixed.upperHolomorphic z Z) (matrixDiff_const _ _)
  have TT(u:ℂ)(Z:1/2<u.im):lower Q u=AdS5CFT4.Perturbative.QSC.MixedQ.U (U.data.P u) (U.data.R u)*upper Q u:=by
    unfold lower upper Q pairedQ
    have A:=U.mixed.physicalTransport u Z
    unfold lower upper at A
    rw [A,Matrix.mul_assoc]
  exact ⟨U.data,U.actualP,U.actualR,⟨U.mixed,Pair,Q,rfl,PN,MR,TT,
    fun z Z p=>normalized_Q_raising _ p (PN z Z)⟩⟩

theorem BuiltAnalyticTrials.normalizedTrial_actual {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(x:E)(z:ℂ):
    (B.normalizedTrial x).mixed.Q z=pairedQ (T.p x 0) (T.d x) ((B.trials.trial x).mixed.Q z):=rfl

theorem BuiltAnalyticTrials.scaleNonzero {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(x:E):
    sympPair (kinLeading (T.p x 0) (T.d x)) 0 3≠0∧
      sympPair (kinLeading (T.p x 0) (T.d x)) 1 2≠0:=by
  let U:=B.trials.trial x
  have HI:0<Complex.I.im:=by simp
  exact physicalPair_two_ne (T.p x 0) (T.d x) (U.mixed.Q I)
    (U.mixed.actual_nonsingular (T.dLow x) (T.dHigh x) I HI) (B.original_pair x I)

#print axioms BuiltAnalyticTrials.original_pair
#print axioms BuiltAnalyticTrials.normalizedTrial_actual
end AdS5CFT4.Perturbative.QSC.MixedQ
