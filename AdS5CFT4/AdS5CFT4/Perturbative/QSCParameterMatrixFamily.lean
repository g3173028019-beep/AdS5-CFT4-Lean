import AdS5CFT4.Perturbative.QSCParameterSeedFamily
import AdS5CFT4.Perturbative.QSCParameterRemainder
import AdS5CFT4.Perturbative.QSCPhysicalSeedLocalBounds

/-! All four finite polynomial seeds and their actual
analytic remainders simultaneously depend continuously
on the same compact trial data. The matrix remainder
uses the original unsymmetric physical transfer factor. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem FamilySeed.remOn {X:KinParameterData E}{i:Fin 4}{k:ℕ}(S:FamilySeed X i k)(r:ℝ)(R:r<X.radius)(a:Fin 4):
    ContinuousOn (fun q:E × ℂ => S.rem q.1 q.2 a) (paramDisk E r):=by
  let F:E → ℂ → ℂ:=fun x w => actualResidual (X.p x) (X.r x) kinM (kinH (X.dim x) i) (S.B x) w a
  let G:E → ℂ → ℂ:=fun x w => S.rem x w a
  have fac(x:E)(w:ℂ):F x w=w^(2*k+1)*G x w:=(S.seed x).factor w a
  have C:ContinuousOn (fun q:E × ℂ => F q.1 q.2) (Set.univ ×ˢ sphere 0 X.radius):=
    (S.residualCont a).mono (fun q Q => ⟨Q.1,sphere_subset_closedBall Q.2⟩)
  have D(x:E):DifferentiableOn ℂ (G x) (closedBall 0 X.radius):=
    analytic_remainder_disk (F x) (G x) (2*k+1) _ (S.residualDiff x a) ((S.seed x).regular.2 a) (fac x)
  exact cauchy_remainder_param F G (2*k+1) X.radius r X.radiusPos R C D fac

structure FamilyMatrixSeed(X:KinParameterData E)(k:ℕ) where
  cols:∀i:Fin 4,FamilySeed X i k

def FamilyMatrixSeed.at {X:KinParameterData E}{k:ℕ}(S:FamilyMatrixSeed X k)(x:E):
    KinMatrixSeed (X.p x) (X.r x) (X.dim x) k:=⟨fun i => (S.cols i).seed x⟩

theorem FamilyMatrixSeed.matrixCont {X:KinParameterData E}{k:ℕ}(S:FamilyMatrixSeed X k):
    Continuous (fun q:E × ℂ => (S.at q.1).matrix q.2):=
  continuous_matrix (fun a i => (S.cols i).joint a)

theorem FamilyMatrixSeed.remCont {X:KinParameterData E}{k:ℕ}(S:FamilyMatrixSeed X k)(r:ℝ)(R:r<X.radius):
    ContinuousOn (fun q:E × ℂ => (S.at q.1).residual q.2) (paramDisk E r):=by
  apply continuousOn_pi.mpr
  intro a
  apply continuousOn_pi.mpr
  intro i
  exact (S.cols i).remOn r R a

theorem FamilyMatrixSeed.correctedCont {X:KinParameterData E}{k:ℕ}(S:FamilyMatrixSeed X k)(r:ℝ)(R:r<X.radius):
    ContinuousOn (fun q:E × ℂ => (S.at q.1).correctedResidual q.2) (paramDisk E r):=by
  let K:=paramDisk E r
  have U:K⊆paramDisk E X.radius:=fun q Q => ⟨Q.1,closedBall_subset_closedBall R.le Q.2⟩
  have P:ContinuousOn (fun q:E × ℂ => X.p q.1 q.2) K:=continuousOn_pi.mpr (fun a => (X.pCont a).mono U)
  have T:ContinuousOn (fun q:E × ℂ => X.r q.1 q.2) K:=continuousOn_pi.mpr (fun a => (X.rCont a).mono U)
  have V:ContinuousOn (fun q:E × ℂ => vecMulVec (X.p q.1 q.2) (X.r q.1 q.2)) K:=by
    apply continuousOn_pi.mpr
    intro a
    apply continuousOn_pi.mpr
    intro i
    exact ((X.pCont a).mono U).mul ((X.rCont i).mono U)
  have W:ContinuousOn (fun q:E × ℂ => (S.at q.1).residual q.2) K:=S.remCont r R
  have J:ContinuousOn (fun q:E × ℂ => vecMulVec (X.p q.1 q.2) (X.r q.1 q.2)*(S.at q.1).residual q.2) K:=V.mul W
  have A:ContinuousOn (fun q:E × ℂ => q.2/2) K:=continuous_snd.continuousOn.div_const _
  have L:ContinuousOn (fun q:E × ℂ => (q.2/2) • (vecMulVec (X.p q.1 q.2) (X.r q.1 q.2)*(S.at q.1).residual q.2)) K:=A.smul J
  exact W.add L

theorem family_matrix_seed(X:KinParameterData E)(n:ℕ):Nonempty (FamilyMatrixSeed X (n+1)):=
  ⟨⟨fun i => Classical.choice (family_seed_exists X i n)⟩⟩

#print axioms FamilySeed.remOn
#print axioms FamilyMatrixSeed.correctedCont
#print axioms family_matrix_seed
end AdS5CFT4.Perturbative.QSC.MixedQ
