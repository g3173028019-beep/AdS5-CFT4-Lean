import AdS5CFT4.Perturbative.QSCOmegaFixedFamilyMoments
import AdS5CFT4.Perturbative.QSCOmegaClosedGluing

/-! Continuous actual nonlinear first-cut residual at every physical
rapidity including each branch point, plus the finite asymptotic
phase and Pfaffian residual. No discrete fitting or inferred zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.familyResidual {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E)(t:ℝ):Vec4:=
  omegaPhysicalRegular g (B.bankQ g false p) (B.bankQ g true p) (B.familyMode g p) t *ᵥ
    chiAction (B.bankQ g false p t)-B.bankQ g true p t

theorem BuiltAnalyticTrials.familyRegular_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(t:ℝ)(P:t∈Icc (-2*g) (2*g)):
    Continuous (fun p:E=>omegaPhysicalRegular g (B.bankQ g false p) (B.bankQ g true p) (B.familyMode g p) t):=by
  obtain ⟨M,M0,H⟩:=B.expDensity_uniform_holder g G
  have C:Continuous (fun p:E=>B.familyMode g p+B.familyMoment g p):=
    (B.familyMode_cont g G).add (B.familyMoment_cont g G)
  have X:Omega.expReal t∈Icc (Omega.cutLo g) (Omega.cutHi g):=by
    change Omega.expReal t∈Omega.cutSegment g
    rw [←Omega.expReal_image g G]
    exact ⟨t,P,rfl⟩
  exact omega_family_regular_cont (Omega.cutLo g) (Omega.cutHi g) (Omega.expReal t) M X
    (B.expDensity g) (fun p=>B.familyMode g p+B.familyMoment g p) (I/(2*Real.pi))
    (B.expDensity_joint_cont g G) C M0 H

theorem BuiltAnalyticTrials.familyResidual_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g)(t:ℝ)(P:t∈Icc (-2*g) (2*g)):
    Continuous (fun p:E=>B.familyResidual g p t):=by
  have Q(k:Fin 4):Continuous (fun p:E=>B.bankQ g false p t k):=
    (continuous_apply k).comp (compact_cut_family_point_cont (-2*g) (2*g) t
      (B.bankQ g false) (B.bankJoint_cont g G false) P)
  have U(k:Fin 4):Continuous (fun p:E=>B.bankQ g true p t k):=
    (continuous_apply k).comp (compact_cut_family_point_cont (-2*g) (2*g) t
      (B.bankQ g true) (B.bankJoint_cont g G true) P)
  have L(k:Fin 4):Continuous (fun p:E=>chiAction (B.bankQ g false p t) k):=by
    fin_cases k
    · exact (Q 3).neg
    · exact Q 2
    · exact (Q 1).neg
    · exact Q 0
  have A(i j:Fin 4):Continuous (fun p:E=>omegaPhysicalRegular g (B.bankQ g false p)
      (B.bankQ g true p) (B.familyMode g p) t i j * chiAction (B.bankQ g false p t) j):=
    ((continuous_apply j).comp ((continuous_apply i).comp (B.familyRegular_cont g G t P))).mul (L j)
  apply continuous_pi
  intro i
  unfold BuiltAnalyticTrials.familyResidual
  change Continuous (fun p:E=>(∑j:Fin 4,omegaPhysicalRegular g (B.bankQ g false p)
    (B.bankQ g true p) (B.familyMode g p) t i j *chiAction (B.bankQ g false p t) j)-B.bankQ g true p t i)
  simp only [Fin.sum_univ_four]
  exact ((((A i 0).add (A i 1)).add (A i 2)).add (A i 3)).sub (U i)

def BuiltAnalyticTrials.familyChargeResidual {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):OmegaCoeff:=
  let J:=B.familyMoment g p
  ![J 0 2,J 0 3,J 1 2,J 1 3,J 0 1*J 2 3-(Complex.sin ((Real.pi:ℂ)*(T.d p:ℂ)/2))^2]

theorem BuiltAnalyticTrials.familyChargeResidual_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)
    (g:ℝ)(G:0<g):Continuous (B.familyChargeResidual g):=by
  have J(i j:Fin 4):Continuous (fun p:E=>B.familyMoment g p i j):=
    (continuous_apply j).comp ((continuous_apply i).comp (B.familyMoment_cont g G))
  have T0:Continuous (fun p:E=>(Complex.sin ((Real.pi:ℂ)*(T.d p:ℂ)/2))^2):=by
    have D:Continuous (fun p:E=>(T.d p:ℂ)):=Complex.continuous_ofReal.comp T.dCont
    fun_prop
  have L:=((J 0 1).mul (J 2 3)).sub T0
  apply continuous_pi
  intro k
  fin_cases k
  · exact J 0 2
  · exact J 0 3
  · exact J 1 2
  · exact J 1 3
  · exact L

theorem BuiltAnalyticTrials.familyChargeResidual_zero {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):
    B.familyChargeResidual g p=0 ↔
      kinPhaseSupport (B.familyMoment g p) ∧
      B.familyMoment g p 0 1*B.familyMoment g p 2 3=(Complex.sin ((Real.pi:ℂ)*(T.d p:ℂ)/2))^2:=by
  let J:=B.familyMoment g p
  have S:Jᵀ= -J:=Omega.moment_skew g (B.bankQ g false p) (B.bankQ g true p)
  constructor
  · intro H
    have X(k:Fin 5):B.familyChargeResidual g p k=0:=congrFun H k
    refine ⟨⟨S,X 0,X 1,X 2,X 3⟩,?_⟩
    exact sub_eq_zero.mp (X 4)
  · rintro ⟨⟨_,A,B0,C,D⟩,V⟩
    funext k
    fin_cases k
    · exact A
    · exact B0
    · exact C
    · exact D
    · exact sub_eq_zero.mpr V

#print axioms BuiltAnalyticTrials.familyResidual_cont
#print axioms BuiltAnalyticTrials.familyChargeResidual_cont
#print axioms BuiltAnalyticTrials.familyChargeResidual_zero
end AdS5CFT4.Perturbative.QSC.MixedQ
