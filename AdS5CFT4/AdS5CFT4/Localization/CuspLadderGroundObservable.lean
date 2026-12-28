import AdS5CFT4.Localization.CuspLadderResidualGlobal
import AdS5CFT4.Localization.CuspLadderMeasuredObservable
/-! True bounded-potential expectation stability of the generic
ground against any original admissible Trial. No convergence
or differentiability of an eigenstate is inferred solely from
an eigenvalue's continuity. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderBirman
open Perturbative.CuspLadder
open LadderFinite (bounded_sq_int abs_sq_difference)

theorem actual_potential_stability{κ φ a η:ℝ}(P:-1<Real.cos φ)(S:PositiveState κ φ a)
    (T:Trial)(H:0<η):
    |potential φ T-potential φ S.trial|≤peak φ*(η+(1+1/η)*((∫x,diff S T x^2)/trialNorm T)):=by
  let m:=potential φ S.trial
  let c:=(T.f 0/S.trial.f 0)^2
  have U:0 ≤ m ∧ m ≤ peak φ:=⟨potential_nonneg P S.trial,potential_upper P S.trial⟩
  have WF:Measurable T.f:=(continuous_iff_continuousAt.mpr (fun x=>(T.jet x).continuousAt)).measurable
  have WG:Measurable S.trial.f:=(continuous_iff_continuousAt.mpr (fun x=>(S.trial.jet x).continuousAt)).measurable
  have W0:Measurable (fun x=>shape φ x-m):=(shape_cont P).measurable.sub measurable_const
  have A(x:ℝ):|shape φ x-m|≤peak φ:=abs_le.mpr ⟨by linarith [(shape_bound P x).1,U.2],by linarith [(shape_bound P x).2,U.1]⟩
  have I:=bounded_sq_int (fun x=>shape φ x-m) T.f (peak φ) W0 WF A T.norm_L1
  have J:=bounded_sq_int (fun x=>shape φ x-m) S.trial.f (peak φ) W0 WG A S.trial.norm_L1
  have Z:(∫x,(shape φ x-m)*S.trial.f x^2)=0:=by
    simp_rw [sub_mul]
    rw [integral_sub (actual_potential_L1 P S.trial) (S.trial.norm_L1.const_mul m),integral_const_mul]
    change (∫x,shape φ x*S.trial.f x^2)-m*trialNorm S.trial=0
    have N:trialNorm S.trial≠0:=S.trial.norm_pos.ne'
    unfold m potential
    rw [div_mul_cancel₀ _ N,sub_self]
  let f:=fun x=>(shape φ x-m)*T.f x^2-c*((shape φ x-m)*S.trial.f x^2)
  have E1:Integrable f:=I.sub (J.const_mul c)
  have E2:Integrable (fun x=>peak φ*(η*T.f x^2+(1+1/η)*diff S T x^2)):=
    ((T.norm_L1.const_mul η).add ((diff_L1_sq S T).const_mul _)).const_mul _
  have E3(x:ℝ):|f x|≤peak φ*(η*T.f x^2+(1+1/η)*diff S T x^2):=by
    have Q:f x=(shape φ x-m)*(T.f x^2-((T.f 0/S.trial.f 0)*S.trial.f x)^2):=by unfold f c;ring
    rw [Q,abs_mul]
    have B:=mul_le_mul_of_nonneg_right (A x) (abs_nonneg (T.f x^2-((T.f 0/S.trial.f 0)*S.trial.f x)^2))
    exact B.trans (mul_le_mul_of_nonneg_left (abs_sq_difference _ _ η H) (peak_pos P).le)
  have E:|(∫x,f x)|≤∫x,peak φ*(η*T.f x^2+(1+1/η)*diff S T x^2):=
    (abs_integral_le_integral_abs (f:=f)).trans (integral_mono E1.abs E2 E3)
  have B:(∫x,f x)=(∫x,shape φ x*T.f x^2)-m*trialNorm T:=by
    unfold f
    rw [integral_sub I (J.const_mul c),integral_const_mul,Z,mul_zero,sub_zero]
    simp_rw [sub_mul]
    rw [integral_sub (actual_potential_L1 P T) (T.norm_L1.const_mul m),integral_const_mul]
    rfl
  rw [B,integral_const_mul,integral_add (T.norm_L1.const_mul η) ((diff_L1_sq S T).const_mul _),integral_const_mul,integral_const_mul] at E
  change |(∫x,shape φ x*T.f x^2)-m*trialNorm T|≤peak φ*(η*trialNorm T+(1+1/η)*(∫x,diff S T x^2)) at E
  have N:0<trialNorm T:=T.norm_pos
  have D:=div_le_div_of_nonneg_right E N.le
  have D1:|((∫x,shape φ x*T.f x^2)-m*trialNorm T)/trialNorm T|≤(peak φ*(η*trialNorm T+(1+1/η)*(∫x,diff S T x^2)))/trialNorm T:=by rw [abs_div,abs_of_pos N];exact D
  -- Undo the normalization only after the integral inequality.
  have E0:((∫x,shape φ x*T.f x^2)-m*trialNorm T)/trialNorm T=potential φ T-m:=by unfold potential;field_simp [N.ne']
  have E4:(peak φ*(η*trialNorm T+(1+1/η)*(∫x,diff S T x^2)))/trialNorm T=
      peak φ*(η+(1+1/η)*((∫x,diff S T x^2)/trialNorm T)):=by field_simp [N.ne'] <;>ring
  rw [E0,E4] at D1
  exact D1

theorem measured_deficit_bound{κ φ a:ℝ}(K:0<κ)(P:-1<Real.cos φ)(A:0<a)
    (S:PositiveState κ φ a):∃C:ℝ,0≤C ∧ ∀T:Trial,∀η>0,
      |potential φ T-potential φ S.trial|≤peak φ*(η+(1+1/η)*C*(rayleigh κ φ T+a^2)):=by
  obtain ⟨C,C0,H⟩:=fixed_ground_stability K P A S
  refine ⟨C,C0,?_⟩
  intro T η Eta
  have E:=actual_potential_stability P S T Eta
  have U:=H T
  have N:0<trialNorm T:=T.norm_pos
  have W:resMass S T=(rayleigh κ φ T+a^2)*trialNorm T:=actual_ground_form K P A S T
  rw [W] at U
  have V:((∫x,diff S T x^2)/trialNorm T)≤C*(rayleigh κ φ T+a^2):=by
    apply (div_le_iff₀ N).mpr
    nlinarith only [U]
  have X:=mul_le_mul_of_nonneg_left V (show 0≤1+1/η by positivity)
  have Y:=mul_le_mul_of_nonneg_left (add_le_add (le_refl η) X) (peak_pos P).le
  rw [←mul_assoc] at Y
  exact E.trans Y

#print axioms actual_potential_stability
#print axioms measured_deficit_bound
end AdS5CFT4.Localization.LadderBirman
