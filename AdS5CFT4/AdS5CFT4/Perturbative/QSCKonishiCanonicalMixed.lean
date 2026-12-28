import AdS5CFT4.Perturbative.QSCKonishiSeedIndependence
import AdS5CFT4.Perturbative.QSCGlobalUpperTransport

/-! The actual infinite ordered mixed-Q limit is
independent of the choice of order-16 analytic seed
and of high-chart continuation height. This rules out
hidden seed choices when following the same physical
P/d data across overlapping compact trial families. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open AdS5CFT4.Perturbative.QSC.Transfer
open scoped Matrix.Norms.Operator Topology

theorem norm_inverse_power_tends(z:ℂ)(ρ:ℝ)(Z:High ρ z)(K:ℝ)(s:ℕ)(S:0<s):
    Tendsto (fun n:ℕ => K/‖rising z n‖^s) atTop (𝓝 0):=by
  have H:=((vertical_inverse_tendsto z ρ Z).norm.pow s).const_mul K
  simpa only [norm_inv,norm_zero,zero_pow S.ne',mul_zero,inv_pow,div_eq_mul_inv] using H

theorem full_seed_relative_tends {p r:ℂ  →  Vec4}{d:ℝ}(S T:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(D:4<d)(E:d<5)(L:∀a,p 0 a*r 0 a=kinProducts d a)
    (z:ℂ)(Z:High B.radius z):
    Tendsto (fun n:ℕ => (S.full (rising z n))⁻¹*T.full (rising z n)) atTop (𝓝 1):=by
  obtain ⟨G,GC,J⟩:=kin_seed_difference S T P R D E L
  have M:=GC.tendsto.comp (vertical_inverse_tendsto z B.radius Z)
  let K:=‖G 0‖+1
  have H:∀ᶠ n in atTop,‖G (rising z n)⁻¹‖≤K:=
    (M.norm.eventually_lt_const (by unfold K;linarith)).mono (fun _ => LT.lt.le)
  let F:ℕ  →  Mat4:=fun n => (S.full (rising z n))⁻¹*T.full (rising z n)
  have A:∀ᶠ n in atTop,‖F n-1‖≤B.cap*K/‖rising z n‖^16:=
    H.mono (fun n N0 => full_seed_relative_bound S T B G J D E (rising z n) (high_rising _ _ Z n) K N0)
  have V:Tendsto (fun n:ℕ => ‖F n-1‖) atTop (𝓝 0):=
    squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) A (norm_inverse_power_tends z B.radius Z _ 16 (by decide))
  have W:Tendsto (fun n:ℕ => F n-1) atTop (𝓝 (0:Mat4)):=tendsto_zero_iff_norm_tendsto_zero.mpr V
  have U:=W.add (tendsto_const_nhds (x:=(1:Mat4)))
  rw [zero_add] at U
  exact U.congr (fun n => sub_add_cancel (F n) 1)

theorem ordered_high_tends_identity {p r:ℂ  →  Vec4}{d:ℝ}(S:KinMatrixSeed p r d 16)(B:SeedBounds S)
    (D:4<d)(E:d<5)(N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z):
    Tendsto (fun n:ℕ => orderedLimit (S.defects (rising z n))) atTop (𝓝 1):=by
  let F:ℕ  →  Mat4:=fun n => orderedLimit (S.defects (rising z n))
  have A(n:ℕ):‖F n-1‖≤Real.exp (B.cap^2*majorMass)*(B.cap^2*majorMass)/‖rising z n‖^15:=by
    have H:=high_ordered_close S B D E N _ (high_rising _ _ Z n)
    unfold F
    convert H using 1 <;>ring
  have V:Tendsto (fun n:ℕ => ‖F n-1‖) atTop (𝓝 0):=
    squeeze_zero (fun _ => norm_nonneg _) A (norm_inverse_power_tends z B.radius Z _ 15 (by decide))
  have W:Tendsto (fun n:ℕ => F n-1) atTop (𝓝 (0:Mat4)):=tendsto_zero_iff_norm_tendsto_zero.mpr V
  have U:=W.add (tendsto_const_nhds (x:=(1:Mat4)))
  rw [zero_add] at U
  exact U.congr (fun n => sub_add_cancel (F n) 1)

theorem highQ_seed_independent {p r:ℂ  →  Vec4}{d:ℝ}(S T:KinMatrixSeed p r d 16)(B:SeedBounds S)(C:SeedBounds T)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(D:4<d)(E:d<5)(L:∀a,p 0 a*r 0 a=kinProducts d a)
    (N:∀w,r w⬝ᵥp w=0)(z:ℂ)(Z:High B.radius z)(W:High C.radius z):
    S.highQ z=T.highQ z:=by
  have A:=full_seed_relative_tends S T B P R D E L z Z
  have V:=ordered_high_tends_identity T C D E N z W
  have H:=A.mul V
  rw [one_mul] at H
  have J:Tendsto (fun n:ℕ => (S.full (rising z n))⁻¹*T.highQ (rising z n)) atTop (𝓝 1):=by
    apply H.congr
    intro n
    unfold KinMatrixSeed.highQ builtQ
    exact Matrix.mul_assoc _ _ _
  symm
  exact high_normalized_unique S B D E N T.highQ z Z
    (fun n => high_actual_transport T C D E N _ (high_rising _ _ W n)) J

theorem globalQ_seed_independent {p r:ℂ  →  Vec4}{d:ℝ}(S T:KinMatrixSeed p r d 16)(B:SeedBounds S)(C:SeedBounds T)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(D:4<d)(E:d<5)(L:∀a,p 0 a*r 0 a=kinProducts d a)
    (N:∀w,r w⬝ᵥp w=0)(Pphys Rphys:ℂ → Vec4)(H K:ℝ)
    (BH:∀z,Above H z → High B.radius z)(CK:∀z,Above K z → High C.radius z)
    (F:∀z,Above H z → S.highQ z=zTransfer Pphys Rphys z*S.highQ (z+I))
    (J:∀z,Above K z → T.highQ z=zTransfer Pphys Rphys z*T.highQ (z+I)):
    extendUpper Pphys Rphys S.highQ H=extendUpper Pphys Rphys T.highQ K:=by
  funext z
  obtain ⟨n,A⟩:=above_exists (max H K) z
  have H0:Above H (rising z n):=(le_max_left _ _).trans_lt A
  have K0:Above K (rising z n):=(le_max_right _ _).trans_lt A
  rw [extend_at_any_height _ _ _ H F z n H0,extend_at_any_height _ _ _ K J z n K0]
  rw [highQ_seed_independent S T B C P R D E L N _ (BH _ H0) (CK _ K0)]

#print axioms highQ_seed_independent
#print axioms globalQ_seed_independent
end AdS5CFT4.Perturbative.QSC.MixedQ
