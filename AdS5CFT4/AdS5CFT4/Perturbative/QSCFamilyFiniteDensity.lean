import AdS5CFT4.Perturbative.QSCFamilyFiniteWedgeLipschitz
import AdS5CFT4.Perturbative.QSCFamilyFiniteBank

/-! The physical exponential-cut density of the actual finite
normalized QQ chains has an error with a vanishing uniform
half-Hölder seminorm and exact endpoint zero. This uses the
analytic error on the root circle, not a differentiability
assumption about numerically interpolated cut samples. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter Metric
open AdS5CFT4.Perturbative.QSC.ShortCut
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def BuiltAnalyticTrials.densityFinite {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)(p:E):ℝ→Mat4:=
  omegaExpDensity (B.bankFinite g n false p) (B.bankFinite g n true p)

def BuiltAnalyticTrials.densityError {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(n:ℕ)(p:E):ℝ→Mat4:=
  B.densityFinite g n p-B.expDensity g p

theorem BuiltAnalyticTrials.densityError_holder {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g)(ε:ℝ)(E0:0<ε):
    ∀ᶠn:ℕ in atTop,∀p:E,∀x∈Omega.cutSegment g,∀y∈Omega.cutSegment g,
      ‖B.densityError g n p y-B.densityError g n p x‖≤ε*Real.sqrt |y-x|:=by
  obtain ⟨M,M0,H⟩:=omega_exp_root_holder g G
  have J:0<max 1 M:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [B.wedgeError_lipschitz g G (ε/max 1 M) (div_pos E0 J)] with n N p x X y Y
  unfold BuiltAnalyticTrials.densityError BuiltAnalyticTrials.densityFinite BuiltAnalyticTrials.expDensity
    BuiltAnalyticTrials.bankFinite BuiltAnalyticTrials.bankQ
  simp only [Pi.sub_apply]
  rw [omega_exp_wedge_root g G _ _ y Y,omega_exp_wedge_root g G _ _ y Y,
    omega_exp_wedge_root g G _ _ x X,omega_exp_wedge_root g G _ _ x X]
  have rootMem(v:ℝ)(V:v∈Omega.cutSegment g):upperRoot g (Real.log v/(2*Real.pi))∈unitRootCircle:=by
    simp [unitRootCircle,mem_sphere_iff_norm,upperRoot_closed_norm g _ G (omega_exp_root_closed g G v V)]
  have E:=N p _ (rootMem x X) _ (rootMem y Y)
  refine E.trans ?_
  calc
    _≤(ε/max 1 M)*(M*Real.sqrt |y-x|):=mul_le_mul_of_nonneg_left (H x X y Y) (div_nonneg E0.le J.le)
    _≤(ε/max 1 M)*(max 1 M*Real.sqrt |y-x|):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        (div_nonneg E0.le J.le)
    _=_:=by field_simp [J.ne']

theorem BuiltAnalyticTrials.densityFinite_endpoints {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g)(n:ℕ)(p:E):
    B.densityFinite g n p (Omega.cutLo g)=0∧B.densityFinite g n p (Omega.cutHi g)=0:=by
  unfold BuiltAnalyticTrials.densityFinite BuiltAnalyticTrials.bankFinite
  exact analytic_wedge_endpoints g G (T.f p) (B.normalizedUpperFinite n p)

theorem BuiltAnalyticTrials.densityError_endpoints {T:AnalyticTrialFamily E}(B:BuiltAnalyticTrials T)(g:ℝ)(G:0<g)(n:ℕ)(p:E):
    B.densityError g n p (Omega.cutLo g)=0∧B.densityError g n p (Omega.cutHi g)=0:=by
  have A:B.densityFinite g n p (Omega.cutLo g)=0:=(B.densityFinite_endpoints g G n p).1
  have D:B.densityFinite g n p (Omega.cutHi g)=0:=(B.densityFinite_endpoints g G n p).2
  have J:B.expDensity g p (Omega.cutLo g)=0:=(B.familyDensity_endpoints g G p).1
  have K:B.expDensity g p (Omega.cutHi g)=0:=(B.familyDensity_endpoints g G p).2
  unfold BuiltAnalyticTrials.densityError
  simp only [Pi.sub_apply,A,D,J,K,sub_self,and_self]

#print axioms BuiltAnalyticTrials.densityError_holder
#print axioms BuiltAnalyticTrials.densityError_endpoints
end AdS5CFT4.Perturbative.QSC.MixedQ
