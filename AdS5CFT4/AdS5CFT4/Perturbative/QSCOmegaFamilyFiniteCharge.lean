import AdS5CFT4.Perturbative.QSCOmegaFamilyFiniteMoments

/-! Uniform convergence of the actual finite-height charge residual
and eliminated physical phase mode. The strict Δ window excludes the
integer denominators; no denominator bound is assumed for arbitrary
floating-point columns. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem compact_param_uniform_comp {V Y:Type*} [NormedAddCommGroup V] [ProperSpace V] [PseudoMetricSpace Y]
    (f:ℕ→E→V)(u:E→V)(H:TendstoUniformlyOn f u atTop univ)(C:Continuous u)
    (h:E × V→Y)(HC:Continuous h):
    TendstoUniformlyOn (fun n p=>h (p,f n p)) (fun p=>h (p,u p)) atTop univ:=by
  obtain ⟨M,L⟩:=(isCompact_univ : IsCompact (univ:Set E)).exists_bound_of_continuousOn C.continuousOn
  let S:Set (E × V):=univ ×ˢ closedBall 0 (max 1 M+1)
  have U:UniformContinuousOn h S:=(isCompact_univ.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous HC.continuousOn
  have J:TendstoUniformlyOn (fun n p=>(p,f n p)) (fun p=>(p,u p)) atTop univ:=by
    rw [Metric.tendstoUniformlyOn_iff] at H ⊢
    intro ε E0
    filter_upwards [H ε E0] with n N p P
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨E0,N p P⟩
  apply UniformContinuousOn.comp_tendstoUniformlyOn_eventually _ _ U J
  · rw [Metric.tendstoUniformlyOn_iff] at H
    filter_upwards [H 1 zero_lt_one] with n N p P
    refine ⟨mem_univ _,?_⟩
    rw [mem_closedBall,dist_zero_right]
    have K:‖u p-f n p‖<1:=by simpa only [dist_eq_norm] using N p P
    calc
      ‖f n p‖≤‖u p-f n p‖+‖u p‖:=by
        have V:=norm_sub_le (u p) (u p-f n p)
        rwa [sub_sub_cancel,add_comm] at V
      _≤max 1 M+1:=by linarith [L p P,le_max_right 1 M]
  · intro p P
    refine ⟨mem_univ _,?_⟩
    rw [mem_closedBall,dist_zero_right]
    linarith [L p P,le_max_right 1 M]

theorem omegaMode_continuous:Continuous omegaMode:=by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;>fin_cases j <;>simp [omegaMode,AdS5CFT4.Perturbative.QSC.matrix] <;>fun_prop

theorem kinPhaseMode_param_cont(T:AnalyticTrialFamily E):
    Continuous (fun p:E × Mat4=>kinPhaseMode (T.d p.1) p.2):=by
  have J(i j:Fin 4):Continuous (fun p:E × Mat4=>p.2 i j):=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  have P:Continuous (fun p:E × Mat4=>kinPhase (T.d p.1)):=
    kinPhase_continuous.comp (T.dCont.comp continuous_fst)
  have Q:Continuous (fun p:E × Mat4=>(kinPhase (T.d p.1))⁻¹):=
    P.inv₀ (fun p=>kin_phase_ne_zero _)
  have U:Continuous (fun p:E × Mat4=> -p.2 0 1*(1+kinPhase (T.d p.1))/(1-kinPhase (T.d p.1))):=
    ((J 0 1).neg.mul (continuous_const.add P)).div (continuous_const.sub P)
      (fun p=>sub_ne_zero.mpr (kin_phase_noninteger _ (family_dim_noninteger T p.1)).1.symm)
  have V:Continuous (fun p:E × Mat4=> -p.2 2 3*(1+(kinPhase (T.d p.1))⁻¹)/(1-(kinPhase (T.d p.1))⁻¹)):=
    ((J 2 3).neg.mul (continuous_const.add Q)).div (continuous_const.sub Q)
      (fun p=>sub_ne_zero.mpr (kin_phase_noninteger _ (family_dim_noninteger T p.1)).2.1.symm)
  unfold kinPhaseMode
  apply omegaMode_continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact U
  · exact (continuous_const : Continuous (fun _ : E × Mat4 => (0:ℂ)))
  · exact (continuous_const : Continuous (fun _ : E × Mat4 => (0:ℂ)))
  · exact (continuous_const : Continuous (fun _ : E × Mat4 => (0:ℂ)))
  · exact V

def BuiltAnalyticTrials.modeFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)(p:E):Mat4:=
  kinPhaseMode (T.d p) (B.momentFinite g n p)

theorem BuiltAnalyticTrials.modeFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    TendstoUniformlyOn (B.modeFinite g) (B.familyMode g) atTop univ:=
  compact_param_uniform_comp (V:=Mat4) (Y:=Mat4) (B.momentFinite g) (B.familyMoment g)
    (B.momentFinite_uniform g G) (B.familyMoment_cont g G) _ (kinPhaseMode_param_cont T)

def chargeRead(d:ℝ)(J:Mat4):OmegaCoeff:=
  ![J 0 2,J 0 3,J 1 2,J 1 3,J 0 1*J 2 3-(Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2))^2]

theorem chargeRead_cont(T:AnalyticTrialFamily E):
    Continuous (fun p:E × Mat4=>chargeRead (T.d p.1) p.2):=by
  have J(i j:Fin 4):Continuous (fun p:E × Mat4=>p.2 i j):=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  have S:Continuous (fun p:E × Mat4=>(Complex.sin ((Real.pi:ℂ)*(T.d p.1:ℂ)/2))^2):=by
    have D:Continuous (fun p:E × Mat4=>(T.d p.1:ℂ)):=Complex.continuous_ofReal.comp (T.dCont.comp continuous_fst)
    fun_prop
  have L:=((J 0 1).mul (J 2 3)).sub S
  apply continuous_pi
  intro i
  fin_cases i
  · exact J 0 2
  · exact J 0 3
  · exact J 1 2
  · exact J 1 3
  · exact L

def BuiltAnalyticTrials.chargeFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)(p:E):OmegaCoeff:=
  chargeRead (T.d p) (B.momentFinite g n p)

theorem BuiltAnalyticTrials.chargeFinite_uniform {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g):
    TendstoUniformlyOn (B.chargeFinite g) (B.familyChargeResidual g) atTop univ:=
  compact_param_uniform_comp (V:=Mat4) (Y:=OmegaCoeff) (B.momentFinite g) (B.familyMoment g)
    (B.momentFinite_uniform g G) (B.familyMoment_cont g G) _ (chargeRead_cont T)

#print axioms BuiltAnalyticTrials.modeFinite_uniform
#print axioms BuiltAnalyticTrials.chargeFinite_uniform
end AdS5CFT4.Perturbative.QSC.MixedQ
