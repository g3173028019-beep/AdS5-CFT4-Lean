import AdS5CFT4.Perturbative.QSCOmegaFixedFamilyDensity
import AdS5CFT4.Perturbative.QSCOmegaPhasePhysical

/-! The actual measured source matrix J is continuous for a compact
family of normalized analytic trial data at one fixed coupling. The
physical constant mode can then be eliminated algebraically with
continuous dependence on the nonresonant dimension. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.fixedTrial {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)
    (F:∀p,T.g p=g)(p:E):NormalizedPhysicalTrial g (T.d p) (T.f p):=by
  let V:=B.normalizedTrial p
  refine ⟨V.data,?_,?_,V.mixed⟩
  · rw [←F p];exact V.actualP
  · rw [←F p];exact V.actualR

def BuiltAnalyticTrials.familyMoment {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):Mat4:=
  Omega.momentMatrix g (B.bankQ g false p) (B.bankQ g true p)

theorem BuiltAnalyticTrials.familyMoment_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    Continuous (B.familyMoment g):=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have Q(k:Fin 4):ContinuousOn (fun q : E × ℝ=>B.bankQ g false q.1 q.2 k)
      (univ ×ˢ Icc (-2*g) (2*g)):=(continuous_apply k).comp_continuousOn (B.bankJoint_cont g G false)
  have U(k:Fin 4):ContinuousOn (fun q : E × ℝ=>B.bankQ g true q.1 q.2 k)
      (univ ×ˢ Icc (-2*g) (2*g)):=(continuous_apply k).comp_continuousOn (B.bankJoint_cont g G true)
  have J:ContinuousOn (fun q : E × ℝ=>Omega.cutWedge (B.bankQ g false q.1)
      (B.bankQ g true q.1) i j q.2) (univ ×ˢ Icc (-2*g) (2*g)):=
    ((U i).mul (Q j)).sub ((Q i).mul (U j))
  exact (compact_cut_family_integral_cont (-2*g) (2*g) (fun p t=>Omega.cutWedge
    (B.bankQ g false p) (B.bankQ g true p) i j t) J).const_mul (I/2)

theorem family_dim_noninteger (T:AnalyticTrialFamily E)(p:E)(n:ℤ):T.d p≠n:=by
  intro H
  have A:(4:ℤ)<n:=by exact_mod_cast (H ▸ T.dLow p)
  have B:n<(5:ℤ):=by exact_mod_cast (H ▸ T.dHigh p)
  omega

theorem kinPhase_continuous:Continuous kinPhase:=by
  unfold kinPhase Omega.phase
  fun_prop

theorem continuous_omegaMode {c:E→OmegaCoeff}(C:Continuous c):Continuous (fun p=>omegaMode (c p)):=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have L(k:Fin 5):Continuous (fun p=>c p k):=(continuous_apply k).comp C
  fin_cases i <;>fin_cases j <;>simp [omegaMode,AdS5CFT4.Perturbative.QSC.matrix] <;>fun_prop

def BuiltAnalyticTrials.familyMode {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(p:E):Mat4:=
  kinPhaseMode (T.d p) (B.familyMoment g p)

theorem BuiltAnalyticTrials.familyMode_cont {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    Continuous (B.familyMode g):=by
  have J(i j:Fin 4):Continuous (fun p=>B.familyMoment g p i j):=
    (continuous_apply j).comp ((continuous_apply i).comp (B.familyMoment_cont g G))
  have P:Continuous (fun p=>kinPhase (T.d p)):=kinPhase_continuous.comp T.dCont
  have Q:Continuous (fun p=>(kinPhase (T.d p))⁻¹):=
    P.inv₀ (fun p=>kin_phase_ne_zero _)
  have U:Continuous (fun p=> -B.familyMoment g p 0 1*(1+kinPhase (T.d p))/(1-kinPhase (T.d p))):=
    ((J 0 1).neg.mul (continuous_const.add P)).div (continuous_const.sub P)
      (fun p=>sub_ne_zero.mpr (kin_phase_noninteger _ (family_dim_noninteger T p)).1.symm)
  have V:Continuous (fun p=> -B.familyMoment g p 2 3*(1+(kinPhase (T.d p))⁻¹)/(1-(kinPhase (T.d p))⁻¹)):=
    ((J 2 3).neg.mul (continuous_const.add Q)).div (continuous_const.sub Q)
      (fun p=>sub_ne_zero.mpr (kin_phase_noninteger _ (family_dim_noninteger T p)).2.1.symm)
  unfold BuiltAnalyticTrials.familyMode kinPhaseMode
  apply continuous_omegaMode
  apply continuous_pi
  intro i
  fin_cases i
  · exact U
  · exact (continuous_const : Continuous (fun _ : E => (0:ℂ)))
  · exact (continuous_const : Continuous (fun _ : E => (0:ℂ)))
  · exact (continuous_const : Continuous (fun _ : E => (0:ℂ)))
  · exact V

#print axioms BuiltAnalyticTrials.familyMoment_cont
#print axioms BuiltAnalyticTrials.familyMode_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
