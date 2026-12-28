import AdS5CFT4.Perturbative.QSCParameterData
import AdS5CFT4.Perturbative.QSCParameterSeedStep
import AdS5CFT4.Perturbative.QSCParameterCauchyDivision

/-! The actual finite asymptotic polynomials can be
chosen jointly continuous in all physical trial
parameters. Crucially the new coefficient is obtained
from the measured Cauchy residual, so continuity of
a Taylor coefficient is not an external assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric
open AdS5CFT4.Perturbative.QSC.Transfer

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

structure FamilySeed(X:KinParameterData E)(i:Fin 4)(k:ℕ) where
  seed:∀x:E,ColumnSeed (X.p x) (X.r x) kinM (kinH (X.dim x) i) ((kinLeading (X.p x 0) (X.dim x)).col i) k
  joint:∀a,Continuous (fun q:E × ℂ  =>  (seed q.1).B q.2 a)
  entire:∀x a,Differentiable ℂ (fun w => (seed x).B w a)

def FamilySeed.B {X:KinParameterData E}{i:Fin 4}{k:ℕ}(S:FamilySeed X i k)(x:E):ℂ  →  Vec4:=(S.seed x).B
def FamilySeed.rem {X:KinParameterData E}{i:Fin 4}{k:ℕ}(S:FamilySeed X i k)(x:E):ℂ  →  Vec4:=(S.seed x).rem

theorem FamilySeed.residualCont {X:KinParameterData E}{i:Fin 4}{k:ℕ}(S:FamilySeed X i k)(a:Fin 4):
    ContinuousOn (fun q:E × ℂ => actualResidual (X.p q.1) (X.r q.1) kinM (kinH (X.dim q.1) i) (S.B q.1) q.2 a)
      (paramDisk E X.radius):=
  family_residual_continuous X.p X.r S.B _ (X.hCont i) kinM X.radius X.radiusLe X.pCont X.rCont S.joint a

theorem FamilySeed.residualDiff {X:KinParameterData E}{i:Fin 4}{k:ℕ}(S:FamilySeed X i k)(x:E)(a:Fin 4):
    DifferentiableOn ℂ (fun w => actualResidual (X.p x) (X.r x) kinM (kinH (X.dim x) i) (S.B x) w a)
      (closedBall 0 X.radius):=
  family_residual_differentiable _ _ _ _ _ _ X.radiusLe (X.pDiff x) (X.rDiff x) (S.entire x) a

theorem FamilySeed.remCont {X:KinParameterData E}{i:Fin 4}{k:ℕ}(S:FamilySeed X i k):
    Continuous (fun x => S.rem x 0):=by
  apply continuous_pi
  intro a
  rw [←continuousOn_univ]
  let F:E  →  ℂ  →  ℂ:=fun x w => actualResidual (X.p x) (X.r x) kinM (kinH (X.dim x) i) (S.B x) w a
  let G:E  →  ℂ  →  ℂ:=fun x w => S.rem x w a
  have fac(x:E)(w:ℂ):F x w=w^(2*k+1)*G x w:=(S.seed x).factor w a
  have C:ContinuousOn (fun q:E × ℂ => F q.1 q.2) (Set.univ ×ˢ sphere 0 X.radius):=
    (S.residualCont a).mono (fun q Q => ⟨Q.1,sphere_subset_closedBall Q.2⟩)
  have D(x:E):DifferentiableOn ℂ (G x) (closedBall 0 X.radius):=
    analytic_remainder_disk (F x) (G x) (2*k+1) _ (S.residualDiff x a) ((S.seed x).regular.2 a) (fac x)
  exact cauchy_center_param isCompact_univ F G (2*k+1) X.radius X.radiusPos C (fun x _ => D x) (fun x _ => fac x)

theorem family_seed_first(X:KinParameterData E)(i:Fin 4):Nonempty (FamilySeed X i 1):=by
  classical
  have A(x:E):∃S:ColumnSeed (X.p x) (X.r x) kinM (kinH (X.dim x) i)
      ((kinLeading (X.p x 0) (X.dim x)).col i) 1,
      S.B=fun _ => (kinLeading (X.p x 0) (X.dim x)).col i:=
    seed_first_exact _ _ _ _ _ (X.pEven x) (X.rEven x)
      (kin_col_homogeneous _ _ _ (X.dimLow x) (X.dimHigh x) (X.products x) i)
  choose S H using A
  refine ⟨⟨S,?_,?_⟩⟩
  · intro a
    have C:Continuous (fun q:E × ℂ => kinLeading (X.p q.1 0) (X.dim q.1) a i):=(X.leadingCont a i).comp continuous_fst
    convert C using 1
    funext q
    rw [H q.1]
    rfl
  · intro x a
    rw [H x]
    exact differentiable_const _

theorem family_seed_next(X:KinParameterData E)(i:Fin 4)(k:ℕ)(K:0<k)
    (S:FamilySeed X i k):Nonempty (FamilySeed X i (k+1)):=by
  classical
  let c:E  →  Vec4:=fun x => (X.operator i k x)⁻¹*ᵥ(-I • S.rem x 0)
  have bC:Continuous (fun x:E=> -I • S.rem x 0):=(S.remCont).const_smul (-I:ℂ)
  have C:Continuous c:=
    (family_matrix_inverse _ (X.operatorCont i k) (X.operatorNe i k K)).matrix_mulVec
      bC
  have V(x:E):X.operator i k x*ᵥc x= -I • S.rem x 0:=by
    unfold c
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (X.operatorNe i k K x)),one_mulVec]
  have A(x:E):∃T:ColumnSeed (X.p x) (X.r x) kinM (kinH (X.dim x) i)
      ((kinLeading (X.p x 0) (X.dim x)).col i) (k+1),
      T.B=fun w a => S.B x w a+w^(2*k)*c x a:=
    seed_next_exact _ _ _ _ _ (X.pEven x) (X.rEven x) k K (S.seed x) (c x) (V x)
  choose T H using A
  refine ⟨⟨T,?_,?_⟩⟩
  · intro a
    have J:Continuous (fun q:E × ℂ => c q.1 a):=((continuous_apply a).comp C).comp continuous_fst
    have M:Continuous (fun q:E × ℂ => q.2^(2*k)*c q.1 a):=(continuous_snd.pow _).mul J
    have Q:Continuous (fun q:E × ℂ => S.B q.1 q.2 a+q.2^(2*k)*c q.1 a):=(S.joint a).add M
    convert Q using 1
    funext q
    rw [H q.1]
  · intro x a
    rw [H x]
    exact (S.entire x a).add ((differentiable_id.pow _).mul (differentiable_const _))

theorem family_seed_exists(X:KinParameterData E)(i:Fin 4)(n:ℕ):Nonempty (FamilySeed X i (n+1)):=by
  induction n with
  | zero => exact family_seed_first X i
  | succ n ih => 
    obtain ⟨S⟩:=ih
    exact family_seed_next X i (n+1) (by omega) S

#print axioms family_seed_first
#print axioms FamilySeed.remCont
#print axioms family_seed_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
