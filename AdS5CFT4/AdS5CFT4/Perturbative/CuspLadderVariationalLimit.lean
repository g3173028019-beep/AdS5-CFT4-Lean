import AdS5CFT4.Perturbative.CuspLadderGaussianTrial

/-! Actual arbitrary-angle strong effective-coupling limit in the
scalar ladder Schrödinger problem. The matching upper and lower
bounds on the whole Rayleigh infimum follow from a measured
localized Gaussian, not a presumed exact eigenvector or a saddle
expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem good_local_trial {φ:ℝ}(P:-1<cos φ){ε:ℝ}(E:0<ε):
    ∃F:Trial,peak φ-ε<potential φ F:=by
  obtain ⟨δ,D,H⟩:=Metric.continuousAt_iff.mp ((localPotential_cont P).continuousAt (x:=0)) ε E
  let a:ℝ:=2/δ
  have A:0<a:=by unfold a;positivity
  have Q:dist a⁻¹ (0:ℝ)<δ:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos (inv_pos.mpr A)]
    unfold a
    rw [inv_div]
    linarith
  have J:=H Q
  rw [localPotential_zero,Real.dist_eq,abs_lt] at J
  refine ⟨gaussianTrial A,?_⟩
  rw [gaussian_potential A φ]
  linarith [J.1]

theorem true_rayleigh_strong {φ:ℝ}(P:-1<cos φ):
    Tendsto (fun κ:ℝ=>groundEnergy κ φ/κ) atTop (𝓝 (-(peak φ))) :=by
  apply Metric.tendsto_atTop.2
  intro ε E
  obtain ⟨F,Q⟩:=good_local_trial P (show 0<ε/2 by positivity)
  let N:=1+4*kinetic F/ε
  have N1:1≤N:=by
    unfold N
    have J:0≤4*kinetic F/ε:=div_nonneg (mul_nonneg (by norm_num) (kinetic_nonneg F)) E.le
    linarith
  refine ⟨N,fun κ K=>?_⟩
  have Kp:0<κ:=zero_lt_one.trans_le (N1.trans K)
  have L:-(peak φ)≤groundEnergy κ φ/κ:=by
    apply (le_div_iff₀ Kp).2
    convert ground_lower Kp.le P F using 1 <;>ring
  have U:groundEnergy κ φ/κ≤kinetic F/κ-potential φ F:=by
    apply (div_le_iff₀ Kp).2
    have J:=ground_upper Kp.le P F
    unfold rayleigh at J
    convert J using 1
    field_simp [Kp.ne'] <;>ring
  have X:kinetic F/κ<ε/2:=by
    apply (div_lt_iff₀ Kp).2
    have K0:=kinetic_nonneg F
    have J:=mul_le_mul_of_nonneg_right K E.le
    unfold N at J
    have Z:((1+4*kinetic F/ε)*ε)=ε+4*kinetic F:=by field_simp [E.ne'] <;>ring
    rw [Z] at J
    linarith
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr L)]
  linarith

def variationalOmega(κ φ:ℝ):ℝ:=2*sqrt (-(groundEnergy κ φ))

theorem ground_negative_event {φ:ℝ}(P:-1<cos φ):
    ∀ᶠ κ:ℝ in atTop,groundEnergy κ φ<0:=by
  have H:= (true_rayleigh_strong P).eventually_lt_const
    (show -(peak φ)<0 from neg_lt_zero.mpr (peak_pos P))
  filter_upwards [H,eventually_gt_atTop (0:ℝ)] with κ K A
  have Z:groundEnergy κ φ<0*κ:=(div_lt_iff₀ A).mp K
  simpa using Z

theorem actual_omega_strong {φ:ℝ}(P:-1<cos φ):
    Tendsto (fun κ:ℝ=>variationalOmega κ φ/sqrt κ) atTop (𝓝 (2*sqrt (peak φ))):=by
  have H: Tendsto (fun κ:ℝ=> -(groundEnergy κ φ/κ)) atTop (𝓝 (peak φ)):=by
    simpa only [neg_neg] using (true_rayleigh_strong P).neg
  have J:= (continuous_sqrt.tendsto (peak φ)).comp H
  have T:=J.const_mul 2
  apply T.congr'
  filter_upwards [ground_negative_event P,eventually_gt_atTop (0:ℝ)] with κ K A
  change 2*sqrt (-(groundEnergy κ φ/κ))=variationalOmega κ φ/sqrt κ
  unfold variationalOmega
  rw [←neg_div,sqrt_div (neg_nonneg.mpr K.le)]
  ring

theorem peak_readout {φ:ℝ}(P:-1<cos φ):2*sqrt (peak φ)=1/sqrt (2*(1+cos φ)):=by
  have H:0<2*(1+cos φ):=by linarith
  have R:peak φ=1/(4*(2*(1+cos φ))):=by unfold peak;ring
  rw [R,sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one,sqrt_mul (by norm_num:0≤(4:ℝ)),show sqrt (4:ℝ)=2 by norm_num]
  field_simp [(sqrt_pos.mpr H).ne'] <;>ring

theorem arbitrary_angle_ladder_leading {φ:ℝ}(P:-1<cos φ):
    Tendsto (fun κ:ℝ=>variationalOmega κ φ/sqrt κ) atTop (𝓝 (1/sqrt (2*(1+cos φ)))):=by
  rw [←peak_readout P]
  exact actual_omega_strong P

#print axioms true_rayleigh_strong
#print axioms arbitrary_angle_ladder_leading
end AdS5CFT4.Perturbative.CuspLadder
