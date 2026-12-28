import AdS5CFT4.Perturbative.BESCuspDressingKernel
/-! # Positive thermal weighted errors with polynomial majorants.
These estimates avoid uniform small-coupling expansions on an unbounded
rapidity domain. All moments are the actual Bose integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
def weightedAbs (f:ℝ→ℝ):ℝ:=∫s in Ioi (0:ℝ),z s*|f s|
def weightedMajor (a b c:ℝ) (s:ℝ):ℝ:=a*z s+b*boseMoment 2 s+c*boseMoment 4 s
theorem weightedMajor_L1 (a b c:ℝ):IntegrableOn (weightedMajor a b c) (Ioi (0:ℝ)):=
  ((z_L1.const_mul a).add ((bose_L1 2 (by decide)).const_mul b)).add ((bose_L1 4 (by decide)).const_mul c)
theorem weightedMajor_eval (a b c:ℝ):
    (∫s in Ioi (0:ℝ),weightedMajor a b c s)=a*moment 1+b*moment 2+c*moment 4:=by
  unfold weightedMajor
  have A:=integral_add ((z_L1.const_mul a).add ((bose_L1 2 (by decide)).const_mul b)) ((bose_L1 4 (by decide)).const_mul c)
  have B:=integral_add (z_L1.const_mul a) ((bose_L1 2 (by decide)).const_mul b)
  simp only [Pi.add_apply] at A B
  rw [A,B,integral_const_mul,integral_const_mul,integral_const_mul,z_int,bose_eval 2 (by decide),bose_eval 4 (by decide)]
  rfl
theorem weightedMajor_identity (a b c s:ℝ):z s*(a+b*s+c*s^3)=weightedMajor a b c s:=by
  unfold weightedMajor
  rw [←show z s*s=boseMoment 2 s by simpa using thermal_power 1 s,←thermal_power 3];ring
theorem weightedAbs_nonneg (f:ℝ→ℝ):0≤weightedAbs f:=by
  unfold weightedAbs;apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
  exact mul_nonneg (z_pos S) (abs_nonneg _)
theorem weightedAbs_bound (f:ℝ→ℝ) (a b c:ℝ) (H:∀s:ℝ,0<s→|f s|≤a+b*s+c*s^3):
    weightedAbs f≤a*moment 1+b*moment 2+c*moment 4:=by
  have E:∀ᵐ s:ℝ ∂volume.restrict (Ioi 0),‖z s*|f s|‖≤weightedMajor a b c s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (z_pos S) (abs_nonneg _)),←weightedMajor_identity]
    exact mul_le_mul_of_nonneg_left (H s S) (z_pos S)
  have J:=norm_integral_le_of_norm_le (weightedMajor_L1 a b c) E
  change ‖weightedAbs f‖≤_ at J
  rw [Real.norm_eq_abs,abs_of_nonneg (weightedAbs_nonneg f),weightedMajor_eval] at J
  exact J
theorem weightedAbs_L1 (f:ℝ→ℝ) (F:Measurable f) (a b c:ℝ) (H:∀s:ℝ,0<s→|f s|≤a+b*s+c*s^3):
    IntegrableOn (fun s=>z s*|f s|) (Ioi (0:ℝ)):=by
  have M:Measurable (fun s=>|f s|):=continuous_abs.measurable.comp F
  apply (weightedMajor_L1 a b c).mono' (z_meas.mul M).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
  change ‖z s * |f s|‖≤weightedMajor a b c s
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (z_pos S) (abs_nonneg _)),←weightedMajor_identity]
  exact mul_le_mul_of_nonneg_left (H s S) (z_pos S)
theorem weighted_abs_gate (f k:ℝ→ℝ) (B:ℝ) (N:0≤B) (K:∀s:ℝ,|k s|≤B)
    (F:IntegrableOn (fun s=>z s*|f s|) (Ioi (0:ℝ))):
    |∫s in Ioi (0:ℝ),z s*(k s*f s)|≤B*weightedAbs f:=by
  have E:∀ᵐ s:ℝ ∂volume.restrict (Ioi 0),‖z s*(k s*f s)‖≤B*(z s*|f s|):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos S),abs_mul]
    calc _=|k s| *(z s*|f s|):=by ring
         _≤_:=mul_le_mul_of_nonneg_right (K s) (mul_nonneg (z_pos S) (abs_nonneg _))
  have J:=norm_integral_le_of_norm_le (F.const_mul B) E
  rw [Real.norm_eq_abs,integral_const_mul] at J
  exact J
end AdS5CFT4.Perturbative.BES.Cusp
