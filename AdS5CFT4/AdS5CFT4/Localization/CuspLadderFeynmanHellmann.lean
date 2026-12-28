import AdS5CFT4.Localization.CuspLadderGroundObservable
import AdS5CFT4.Localization.CuspLadderCoupling
import AdS5CFT4.Localization.CuspLadderBirmanStrictConcavity
/-! Genuine finite-effective-coupling Feynman–Hellmann theorem
for the selected nonprotected scalar-ladder spectral branch.
A reference-state stability estimate controls nearby measured
ground expectations; the variational squeeze then differentiates
the actual global infimum, not an assumed analytic eigenvector. -/
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman
open Perturbative.CuspLadder
open LadderFinite (actual_coupling_lipschitz)

lemma nearby_deficit{κ κ' φ a:ℝ}(K:0<κ)(K':0<κ')(P:-1<Real.cos φ)
    (S:PositiveState κ φ a)(E:groundEnergy κ φ= -a^2)
    (T:Trial)(H:rayleigh κ' φ T=groundEnergy κ' φ):
    rayleigh κ φ T+a^2≤2*peak φ*|κ'-κ|:=by
  have U:=actual_coupling_lipschitz K' K P
  have V:κ'-κ≤|κ'-κ|:=le_abs_self _
  have W:=mul_le_mul_of_nonneg_right V (potential_nonneg P T)
  have X:=mul_le_mul_of_nonneg_left (potential_upper P T) (abs_nonneg (κ'-κ))
  have R:rayleigh κ φ T=groundEnergy κ' φ+(κ'-κ)*potential φ T:=by rw [←H];unfold rayleigh;ring
  rw [R]
  linarith [(abs_le.mp U).2]

theorem actual_ground_expectation_continuity{κ φ a:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)
    (S:PositiveState κ φ a)(E:groundEnergy κ φ= -a^2):
    ∀ε>0,∃δ>0,∀κ'>0,|κ'-κ|<δ→∀T:Trial,rayleigh κ' φ T=groundEnergy κ' φ→
      |potential φ T-potential φ S.trial|<ε:=by
  obtain ⟨C,C0,H⟩:=measured_deficit_bound K P A S
  intro ε ε0
  let η:=ε/(4*peak φ)
  have Eta:0<η:=by unfold η;positivity [peak_pos P]
  let d:=1+(1+1/η)*C*(2*peak φ^2)
  have D:0<d:=by unfold d;positivity
  let δ:=ε/(4*d)
  have Delta:0<δ:=by unfold δ;positivity
  refine ⟨δ,Delta,?_⟩
  intro κ' K' Kd T HT
  have T0:=H T η Eta
  have U:=nearby_deficit K K' P S E T HT
  have V:=mul_le_mul_of_nonneg_left U (show 0≤(1+1/η)*C by positivity)
  have W:=mul_le_mul_of_nonneg_left V (peak_pos P).le
  have L:peak φ*η=ε/4:=by unfold η;field_simp [(peak_pos P).ne']
  have M:(d-1)*|κ'-κ|≤d*|κ'-κ|:=by nlinarith [abs_nonneg (κ'-κ)]
  have N:=mul_lt_mul_of_pos_left Kd D
  have Q:d*δ=ε/4:=by unfold δ;field_simp [D.ne']
  rw [Q] at N
  unfold d at M
  nlinarith only [T0,W,L,M,N,ε0]

lemma actual_secant_squeeze{κ κ' φ a:ℝ}(K:0<κ)(K':0<κ')(P:-1<Real.cos φ)(D:κ'≠κ)
    (S:PositiveState κ φ a)(E:rayleigh κ φ S.trial=groundEnergy κ φ)
    (T:Trial)(H:rayleigh κ' φ T=groundEnergy κ' φ):
    |(groundEnergy κ' φ-groundEnergy κ φ)/(κ'-κ)+potential φ S.trial|≤
      |potential φ T-potential φ S.trial|:=by
  let d:=κ'-κ
  let e:=groundEnergy κ' φ-groundEnergy κ φ
  let s:=potential φ S.trial
  let t:=potential φ T
  have U:groundEnergy κ' φ≤rayleigh κ' φ S.trial:=ground_upper K'.le P _
  have V:groundEnergy κ φ≤rayleigh κ φ T:=ground_upper K.le P _
  have US:rayleigh κ' φ S.trial=groundEnergy κ φ-d*s:=by rw [←E];unfold rayleigh d s;ring
  have VT:rayleigh κ φ T=groundEnergy κ' φ+d*t:=by rw [←H];unfold rayleigh d t;ring
  rw [US] at U
  rw [VT] at V
  have L:e≤ -d*s:=by unfold e;linarith
  have R: -d*t≤e:=by unfold e;linarith
  change |e/d+s|≤|t-s|
  have N:d≠0:=sub_ne_zero.mpr D
  obtain D0|D0:=lt_or_gt_of_ne N
  · have X: -s≤e/d:=(le_div_iff_of_neg D0).mpr (by nlinarith only [L])
    have Y:e/d≤ -t:=(div_le_iff_of_neg D0).mpr (by nlinarith only [R])
    rw [abs_of_nonneg (by linarith:0≤e/d+s)]
    linarith [neg_le_abs (t-s)]
  · have X:e/d≤ -s:=(div_le_iff₀ D0).mpr (by nlinarith only [L])
    have Y: -t≤e/d:=(le_div_iff₀ D0).mpr (by nlinarith only [R])
    rw [abs_of_nonpos (by linarith: e/d+s≤0)]
    linarith [le_abs_self (t-s)]

theorem actual_feynman_hellmann{κ φ a:ℝ}(K:0<κ)(P:0<φ)(Q:φ<π)(A:0<a)
    (S:PositiveState κ φ a)(E:groundEnergy κ φ= -a^2):
    HasDerivAt (fun k=>groundEnergy k φ) (-potential φ S.trial) κ:=by
  have C:=physical_cos P Q
  have H:rayleigh κ φ S.trial=groundEnergy κ φ:=(actual_state_energy K C A S).trans E.symm
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.2
  intro ε ε0
  obtain ⟨δ,Delta,W⟩:=actual_ground_expectation_continuity K C A S E ε ε0
  have A0:∀ᶠ y:ℝ in 𝓝 κ,0<y:=Ioi_mem_nhds K
  have B0:∀ᶠ y:ℝ in 𝓝 κ,dist y κ<δ:=ball_mem_nhds κ Delta
  filter_upwards [A0.filter_mono nhdsWithin_le_nhds,B0.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with κ' K' Kd D
  have T0:0<κ':=K'
  have D0:κ'≠κ:=D
  have U:|κ'-κ|<δ:=by simpa only [Real.dist_eq] using Kd
  rcases generic_angle_ground T0 P Q with ⟨a',A',B',N',T,E',F'⟩
  have V:=W κ' T0 U T.trial F'
  have L:=actual_secant_squeeze K T0 C D0 S H T.trial F'
  rw [Real.dist_eq,slope_def_field,sub_neg_eq_add]
  exact L.trans_lt V

theorem actual_coupling_derivative_cont{φ:ℝ}(P:0<φ)(Q:φ<π):
    ContinuousOn (fun k=>deriv (fun x=>groundEnergy x φ) k) (Ioi 0):=by
  intro κ K
  have K0:0<κ:=K
  rcases generic_angle_ground K0 P Q with ⟨a,A,B,N,S,E,F⟩
  have J:deriv (fun x=>groundEnergy x φ) κ= -potential φ S.trial:=
    (actual_feynman_hellmann K0 P Q A S E).deriv
  apply Metric.continuousWithinAt_iff.mpr
  intro ε ε0
  obtain ⟨δ,D,H⟩:=actual_ground_expectation_continuity K0 (physical_cos P Q) A S E ε ε0
  refine ⟨δ,D,?_⟩
  intro κ' K' L
  have K'0:0<κ':=K'
  rcases generic_angle_ground K'0 P Q with ⟨a',A',B',N',T,E',F'⟩
  have V:=H κ' K'0 (by simpa only [Real.dist_eq] using L) T.trial F'
  have T0:deriv (fun x=>groundEnergy x φ) κ'= -potential φ T.trial:=
    (actual_feynman_hellmann K'0 P Q A' T E').deriv
  change dist (deriv (fun x=>groundEnergy x φ) κ') (deriv (fun x=>groundEnergy x φ) κ)<ε
  rw [T0,J,Real.dist_eq,show -potential φ T.trial - -potential φ S.trial= -(potential φ T.trial-potential φ S.trial) by ring,abs_neg]
  exact V

#print axioms actual_ground_expectation_continuity
#print axioms actual_feynman_hellmann
#print axioms actual_coupling_derivative_cont
end AdS5CFT4.Localization.LadderBirman
