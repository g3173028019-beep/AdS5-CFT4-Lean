import AdS5CFT4.Moduli.D3StringJunctionEnergy

/-! The genuine competing collapsed-leg limit of a three-string
junction. Weighted transverse length is not a new model: at each
noncollapsed trial vertex it is exactly the minimum of the original
curved NG data (previous result). At a brane vertex the limiting energy
is a sum of the other two strings rather than a fictitious regular
zero-length worldsheet. The finite support bound is for all R^6.
-/
noncomputable section
namespace AdS5CFT4.Moduli.Junction
open AdS5CFT4.SUSY.IIBSpin
open Set UpperHalfPlane
open scoped RealInnerProductSpace BigOperators

def weightedLength (T : Fin 3 → ℝ) (a : Fin 3 → D3Transverse) (K : D3Transverse) : ℝ :=
  ∑ i,T i * ‖a i-K‖

def atVertexForce (T : Fin 3 → ℝ) (a : Fin 3 → D3Transverse) : D3Transverse :=
  (T 1/‖a 1-a 0‖) • (a 1-a 0) + (T 2/‖a 2-a 0‖) • (a 2-a 0)

/-- Actual static energy has pointwise attained straight-leg lower
envelope at every noncollapsed trial vertex, not just the calibrated
one. -/
theorem fixedVertex_minimum {k : ℕ} (hk : 0 < k) {α hInf : ℝ}
    (hα : 0 < α) (hc : 0 ≤ hInf) (P : Fin k → D3Transverse)
    (Q : Fin k → ℝ) (hQ : ∀ i,0 < Q i)
    (p q : Fin 3 → ℤ) (τ : ℍ) (a : Fin 3 → D3Transverse)
    (K : D3Transverse) (hK : ∀ i,K ≠ a i) :
    IsLeast {E : ℝ | ∃ e : Fin 3 → ℝ,
      (∀ i,e i ∈ staticStringEnergies α hInf P Q K (a i)) ∧
      E = ∑ i,junctionTension (p i) (q i) τ * e i}
      (stringTension α * weightedLength (fun i ↦ junctionTension (p i) (q i) τ) a K) := by
  constructor
  · refine ⟨fun i ↦ stringTension α*‖a i-K‖,
      fun i ↦ (actual_static_minimum hk hα hc P Q hQ (hK i)).1,?_⟩
    unfold weightedLength
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rintro E ⟨e,he,rfl⟩
    unfold weightedLength
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show stringTension α*(junctionTension (p i) (q i) τ*‖a i-K‖)=
      junctionTension (p i) (q i) τ*(stringTension α*‖a i-K‖) by ring]
    exact mul_le_mul_of_nonneg_left
      ((actual_static_minimum hk hα hc P Q hQ (hK i)).2 (he i))
      (Real.sqrt_nonneg _)

/-- Supporting-hyperplane bound for a single real NG distance term. -/
theorem support_leg {d : D3Transverse} (dn : d ≠ 0) (w : D3Transverse) :
    ‖d‖ - ⟪d,w⟫/‖d‖ ≤ ‖d-w‖ := by
  have hp := norm_pos_iff.mpr dn
  have C := real_inner_le_norm d (d-w)
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at C
  have E : ‖d‖ - ⟪d,w⟫/‖d‖ = (‖d‖^2-⟪d,w⟫)/‖d‖ := by
    field_simp [hp.ne']
  rw [E,div_le_iff₀ hp]
  nlinarith

/-- If the net outgoing tension of the other two rays is no larger
than the collapsing leg's tension, no finite displacement of the
junction in ANY transverse direction lowers the energy below the
corner. Strict inequality gives a linear positive cost for every
nonzero displacement. -/
theorem corner_support (T : Fin 3 → ℝ) (hT : ∀ i,0 ≤ T i)
    (a : Fin 3 → D3Transverse) (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 0)
    (w : D3Transverse) :
    weightedLength T a (a 0) + (T 0-‖atVertexForce T a‖)*‖w‖ ≤
      weightedLength T a (a 0+w) := by
  have P := mul_le_mul_of_nonneg_left (support_leg (sub_ne_zero.mpr h1) w) (hT 1)
  have Q := mul_le_mul_of_nonneg_left (support_leg (sub_ne_zero.mpr h2) w) (hT 2)
  have R := real_inner_le_norm (atVertexForce T a) w
  rw [atVertexForce,inner_add_left,real_inner_smul_left,real_inner_smul_left] at R
  change T 1/‖a 1-a 0‖*⟪a 1-a 0,w⟫+T 2/‖a 2-a 0‖*⟪a 2-a 0,w⟫ ≤
    ‖atVertexForce T a‖*‖w‖ at R
  unfold weightedLength
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  have H (i : Fin 3) : a i-(a 0+w)=(a i-a 0)-w := by abel
  simp only [H,sub_self,zero_sub,norm_neg,norm_zero,mul_zero,zero_add]
  have U : T 1*‖a 1-a 0‖+T 2*‖a 2-a 0‖-‖atVertexForce T a‖*‖w‖ ≤
    T 1*‖a 1-a 0-w‖+T 2*‖a 2-a 0-w‖ := calc
    _ ≤ T 1*‖a 1-a 0‖+T 2*‖a 2-a 0‖-
        (T 1/‖a 1-a 0‖*⟪a 1-a 0,w⟫+T 2/‖a 2-a 0‖*⟪a 2-a 0,w⟫) := sub_le_sub_left R _
    _ = T 1*(‖a 1-a 0‖-⟪a 1-a 0,w⟫/‖a 1-a 0‖)+
        T 2*(‖a 2-a 0‖-⟪a 2-a 0,w⟫/‖a 2-a 0‖) := by ring
    _ ≤ _ := add_le_add P Q
  calc
    _ = T 0*‖w‖+(T 1*‖a 1-a 0‖+T 2*‖a 2-a 0‖-‖atVertexForce T a‖*‖w‖) := by ring
    _ ≤ T 0*‖w‖+(T 1*‖a 1-a 0-w‖+T 2*‖a 2-a 0-w‖) := add_le_add_right U _
    _ = _ := by ring

theorem corner_global_minimum (T : Fin 3 → ℝ) (hT : ∀ i,0 ≤ T i)
    (a : Fin 3 → D3Transverse) (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 0)
    (hwall : ‖atVertexForce T a‖ ≤ T 0) :
    IsLeast (Set.range (weightedLength T a)) (weightedLength T a (a 0)) := by
  refine ⟨⟨a 0,rfl⟩,?_⟩
  rintro _ ⟨K,rfl⟩
  have H := corner_support T hT a h1 h2 (K-a 0)
  rw [show a 0+(K-a 0)=K by abel] at H
  exact (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hwall) (norm_nonneg _))).trans H

/-- A strict wall inequality excludes *every* noncollapsed competing
junction with the same energy as the corner. -/
theorem corner_strict (T : Fin 3 → ℝ) (hT : ∀ i,0 ≤ T i)
    (a : Fin 3 → D3Transverse) (h1 : a 1 ≠ a 0) (h2 : a 2 ≠ a 0)
    (hwall : ‖atVertexForce T a‖ < T 0) {K : D3Transverse} (hK : K ≠ a 0) :
    weightedLength T a (a 0) < weightedLength T a K := by
  have H := corner_support T hT a h1 h2 (K-a 0)
  rw [show a 0+(K-a 0)=K by abel] at H
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hwall)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hK)))).trans_le H

#print axioms fixedVertex_minimum
#print axioms corner_global_minimum
#print axioms corner_strict
end AdS5CFT4.Moduli.Junction
