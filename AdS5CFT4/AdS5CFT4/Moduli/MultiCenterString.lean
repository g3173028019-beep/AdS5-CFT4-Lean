import AdS5CFT4.Moduli.StretchedString

/-! Physical multicenter D3 fields, including the conformal-throat
constant H∞=0 and the asymptotically flat H∞=1. The sources are removed
from the metric chart. Their totalization is not used in the proof and
finitely many contacts along a nonconstant straight line do not alter
the string energy integral. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix MeasureTheory Set Filter
open scoped BigOperators Interval Topology

def d3Charge (gₛ α : ℝ) (m : ℕ) : ℝ := 4*Real.pi*gₛ*α^2*m

theorem d3Charge_positive {gₛ α : ℝ} {m : ℕ} (hs : 0 < gₛ) (ha : 0 < α) (hm : 0 < m) :
    0 < d3Charge gₛ α m := by unfold d3Charge; positivity

/-- String-frame harmonic function away from the brane sources. The
division operator has a total mathematical value at a pole in Lean;
the physics results below deliberately permit **arbitrary** values there. -/
def multiWarp {k : ℕ} (hInf : ℝ) (P : Fin k → D3Transverse) (Q : Fin k → ℝ) (r : D3Transverse) : ℝ :=
  hInf + ∑ j, Q j / ‖r-P j‖^4

theorem multiWarp_positive {k : ℕ} (hk : 0 < k) {hInf : ℝ} (hInf₀ : 0 ≤ hInf)
    (P : Fin k → D3Transverse) (Q : Fin k → ℝ) (hQ : ∀ j, 0 < Q j) (r : D3Transverse)
    (reg : r ∉ range P) : 0 < multiWarp hInf P Q r := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  apply add_pos_of_nonneg_of_pos hInf₀
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro j _
  exact div_pos (hQ j) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun eq ↦ reg ⟨j,eq.symm⟩))) 4)

/-- Pullback of the singular brane points to a nonconstant straight string
worldsheet has zero one-dimensional measure, even when a third stack
lies on the joining line. -/
theorem line_avoids_sources_ae {k : ℕ} (P : Fin k → D3Transverse)
    {a b : D3Transverse} (hab : a ≠ b) :
    ∀ᵐ t : ℝ ∂volume, AffineMap.lineMap a b t ∉ range P := by
  have hFin : (((AffineMap.lineMap a b : ℝ → D3Transverse) ⁻¹' (range P))).Finite :=
    (Set.finite_range P).preimage (AffineMap.lineMap_injective ℝ hab).injOn
  exact hFin.countable.ae_notMem volume

/-- Warp positivity may fail at the brane sources on a null set. -/
theorem f1_distance_bound_ae {α : ℝ} (hα : 0 < α) (H : ℝ → ℝ)
    (du : ℝ → D3Parallel) (r dr : ℝ → D3Transverse)
    (hH : ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1), 0 < H s) (hr : ContinuousOn r (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt r (dr s) s)
    (hi : IntervalIntegrable dr volume 0 1)
    (hE : IntervalIntegrable (fun s ↦ stringSpeed (H s) (du s) (dr s)) volume 0 1) :
    stringTension α * ‖r 1-r 0‖ ≤ f1Energy α H du dr := by
  unfold f1Energy
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (stringScale_pos hα).le)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hr hd hi]
  exact (intervalIntegral.norm_integral_le_integral_norm (f := dr) zero_le_one).trans
    (intervalIntegral.integral_mono_ae_restrict zero_le_one hi.norm hE
      (hH.mono fun s hs ↦ stringSpeed_lower hs (du s) (dr s)))

/-- Energy set of actual static embeddings, with both parallel endpoints
fixed at zero and the two transverse endpoints fixed at a,b. A placement
of values at isolated chart singularities is deliberately not specified. -/
def staticStringEnergies {k : ℕ} (α hInf : ℝ) (P : Fin k → D3Transverse)
    (Q : Fin k → ℝ) (a b : D3Transverse) : Set ℝ :=
  {E | ∃ (r dr : ℝ → D3Transverse) (u du : ℝ → D3Parallel) (H : ℝ → ℝ),
    r 0 = a ∧ r 1 = b ∧ u 0 = 0 ∧ u 1 = 0 ∧ ContinuousOn r (Icc 0 1) ∧
    ContinuousOn u (Icc 0 1) ∧ (∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt r (dr s) s) ∧
    (∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt u (du s) s) ∧
    IntervalIntegrable dr volume 0 1 ∧
    IntervalIntegrable (fun s ↦ stringSpeed (H s) (du s) (dr s)) volume 0 1 ∧
    (∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1), r s ∉ range P) ∧
    (∀ s, r s ∉ range P → H s = multiWarp hInf P Q (r s)) ∧ E = f1Energy α H du dr}

/-- Global static minimal energy for parallel-brane spatial boundary
conditions in the actual positive-charge multicenter metric. This is an
attained least value, not an ansatz or a near-horizon approximation to
the straight-string tension. -/
theorem actual_static_minimum {k : ℕ} (hk : 0 < k) {α hInf : ℝ} (hα : 0 < α) (hc : 0 ≤ hInf)
    (P : Fin k → D3Transverse) (Q : Fin k → ℝ) (hQ : ∀ i, 0 < Q i)
    {a b : D3Transverse} (hab : a ≠ b) :
    IsLeast (staticStringEnergies α hInf P Q a b) (stringTension α * ‖b-a‖) := by
  constructor
  · let r : ℝ → D3Transverse := AffineMap.lineMap a b
    let H : ℝ → ℝ := fun t ↦ multiWarp hInf P Q (r t)
    have hreg : ∀ᵐ t : ℝ ∂volume, r t ∉ range P := line_avoids_sources_ae P hab
    have hspeed : (fun t ↦ stringSpeed (H t) 0 (b-a)) =ᵐ[volume] (fun _ : ℝ ↦ ‖b-a‖) :=
      hreg.mono fun t ht ↦ transverse_speed (multiWarp_positive hk hc P Q hQ (r t) ht) _
    refine ⟨r,fun _ ↦ b-a,fun _ ↦ 0,fun _ ↦ 0,H,AffineMap.lineMap_apply_zero a b,
      AffineMap.lineMap_apply_one a b,rfl,rfl,?_,continuous_const.continuousOn,
      fun t _ ↦ straight_has_velocity a b t,fun t _ ↦ hasDerivAt_const t _,
      intervalIntegrable_const,?_,ae_restrict_of_ae hreg,fun _ _ ↦ rfl,?_⟩
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (straight_has_velocity a b t).continuousAt).continuousOn
    · exact intervalIntegrable_const.congr_ae (ae_restrict_of_ae hspeed.symm)
    · unfold f1Energy
      rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hspeed)]
      simp
  · rintro E ⟨r,dr,u,du,H,ha,hb,_,_,hr,_,hd,_,hi,he,hreg,hH,rfl⟩
    have hpos := hreg.mono fun t ht ↦ (hH t ht).symm ▸ multiWarp_positive hk hc P Q hQ (r t) ht
    simpa [ha,hb] using f1_distance_bound_ae hα H du r dr hpos hr hd hi he

/-- A rank-N Coulomb configuration names the D3 centers via the
normalization input, not by inferring extra spacetime directions.
The source multiplicities/charges may include coincident stacks. -/
theorem W_mass_static_minimum {N : ℕ} (hN : 0 < N) {gₛ α hInf : ℝ}
    (hs : 0 < gₛ) (hα : 0 < α) (hc : 0 ≤ hInf) (x : Positions N) (a b : Fin N)
    (hab : branePosition α (x a) ≠ branePosition α (x b)) :
    IsLeast (staticStringEnergies α hInf (fun i ↦ branePosition α (x i))
      (fun _ ↦ d3Charge gₛ α 1) (branePosition α (x a)) (branePosition α (x b)))
      (Real.sqrt (massSq (displacement x a b))) := by
  rw [← open_string_mass hα x a b]
  exact actual_static_minimum hN hα hc _ _ (fun _ ↦ d3Charge_positive hs hα Nat.zero_lt_one) hab

#print axioms actual_static_minimum
#print axioms W_mass_static_minimum
end AdS5CFT4.Moduli
