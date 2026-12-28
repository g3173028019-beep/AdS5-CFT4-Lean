import AdS5CFT4.Localization.CuspLadderBirmanFixed
/-! The positive Birman–Schwinger crossing is unique. Actual
kernel monotonicity implies a norm comparison for real symmetric
operators by the modulus Rayleigh argument; the independent
linear 2a/c is strictly increasing. No global negative spectrum
classification is needed for this ground inverse length. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace AdS5CFT4.Localization.LadderBirman
variable (μ:Measure ℝ) [IsProbabilityMeasure μ]

lemma kernel_decay_order{a b:ℝ}(A:0≤a)(B:a≤b)(x y:ℝ):kernel b x y≤kernel a x y:=by
  unfold kernel
  rw [abs_of_nonneg A,abs_of_nonneg (A.trans B)]
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right B (abs_nonneg _)))

lemma actual_pairing_order{a b:ℝ}(A:0≤a)(B:a≤b)(f:Hilbert μ):
    |inner ℝ (operator μ b f) f| ≤ inner ℝ (operator μ a |f|) |f|:=by
  rw [actual_pairing,actual_pairing]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae (pairing_int μ b f f).abs (pairing_int μ a |f| |f|)
  have X:∀ᵐz ∂μ.prod μ,(|f|:Hilbert μ) z.1=|f z.1|:=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_abs f)
  have Y:∀ᵐz ∂μ.prod μ,(|f|:Hilbert μ) z.2=|f z.2|:=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_abs f)
  filter_upwards [X,Y] with z X Y
  unfold pairingDensity
  rw [X,Y,abs_mul,abs_mul,abs_of_pos (kernel_pos b z.1 z.2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (kernel_decay_order A B z.1 z.2) (abs_nonneg _)) (abs_nonneg _)

theorem operator_norm_antitone{a b:ℝ}(A:0≤a)(B:a≤b):
    ‖operator μ b‖≤‖operator μ a‖:=by
  rw [(operator μ b).norm_eq_iSup_rayleighQuotient (operator_symmetric μ b)]
  apply ciSup_le
  intro f
  change |inner ℝ (operator μ b f) f/‖f‖^2| ≤ ‖operator μ a‖
  by_cases F:f=0
  · simp [F]
  have N:0<‖f‖:=norm_pos_iff.mpr F
  rw [abs_div,abs_of_nonneg (sq_nonneg ‖f‖)]
  apply (div_le_iff₀ (sq_pos_of_pos N)).2
  calc
    _ ≤ inner ℝ (operator μ a |f|) |f|:=actual_pairing_order μ A B f
    _ ≤ ‖operator μ a |f|‖*‖|f|‖:=real_inner_le_norm _ _
    _≤(‖operator μ a‖*‖|f|‖)*‖|f|‖:=mul_le_mul_of_nonneg_right ((operator μ a).le_opNorm _) (norm_nonneg _)
    _=_:=by rw [abs_norm];ring

theorem mismatch_strictAnti(c:ℝ)(C:0<c):StrictAntiOn (mismatch μ c) (Ici 0):=by
  intro a A b B L
  unfold mismatch
  have E:=operator_norm_antitone μ A L.le
  have D:2*a/c<2*b/c:=div_lt_div_of_pos_right (by linarith) C
  linarith

theorem unique_positive_crossing(c:ℝ)(C:0<c):
    ∃!a:ℝ,0<a ∧ ‖operator μ a‖=2*a/c:=by
  rcases norm_crossing μ c C with ⟨a,A,B,E⟩
  refine ⟨a,⟨A,E⟩,?_⟩
  intro b H
  have Y:mismatch μ c a=0:=by unfold mismatch;rw [E,sub_self]
  have Z:mismatch μ c b=0:=by unfold mismatch;rw [H.2,sub_self]
  exact (mismatch_strictAnti μ c C).injOn H.1.le A.le (Z.trans Y.symm)

#print axioms operator_norm_antitone
#print axioms unique_positive_crossing
end AdS5CFT4.Localization.LadderBirman
