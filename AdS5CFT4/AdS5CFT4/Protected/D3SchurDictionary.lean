import AdS5CFT4.Protected.D3GiantBranches
import AdS5CFT4.Protected.GiantNormalization

/-! # Finite-rank exclusion, checked independently on the two sides
Bulk: positive-radius energy-saturating D3 probes, using the given background,
RR orientation and quantized flux. Boundary: literal single-column determinant
and single-row trace polynomials with the measured U(N) complex Gaussian.
The radius and allowed positive charges match without identifying norms with
brane actions. Traceless SU(N) does not in general leave these Schurs orthogonal;
J=1 is the decoupled U(1). The classical probe regime is not a controlled bulk
calculation at arbitrary small N or radius. -/
noncomputable section
namespace AdS5CFT4.Protected.D3
open Real

theorem supports (r J : ℕ) (hJ : 0<J) :
    ((∃ s, SphereBPS ((J:ℝ)/(r+1)) s) ↔ J≤r+1) ∧
    (∃ s, AdSBPS ((J:ℝ)/(r+1)) s) := by
  have pos : 0 < (J:ℝ)/(r+1) := by positivity
  have denom : (0:ℝ)<r+1 := by positivity
  have bound : (J:ℝ)/(r+1)≤1 ↔ J≤r+1 := by
    rw [div_le_iff₀ denom,one_mul]
    exact_mod_cast Iff.rfl
  constructor
  · constructor
    · rintro ⟨s,hs⟩
      exact bound.mp ((sphere_radius pos).mp hs).2
    · intro h
      exact ⟨_,(sphere_radius pos).mpr ⟨rfl,bound.mpr h⟩⟩
  · exact ⟨_,(ads_radius pos).mpr rfl⟩

/-- The physical wrapped radius (not its square) is L√(J/N) on either expanded
branch; only the sphere branch requires R≤L. -/
theorem physical_radius {R L p : ℝ} (hR : 0≤R) (hL : 0<L) (hp : 0<p) :
    (SphereBPS p ((R/L)^2) ↔ R=L*sqrt p ∧ p≤1) ∧
    (AdSBPS p ((R/L)^2) ↔ R=L*sqrt p) := by
  have h : (R/L)^2=p ↔ R=L*sqrt p := by
    constructor
    · intro h
      have g := congrArg sqrt h
      rw [Real.sqrt_sq (div_nonneg hR hL.le)] at g
      simpa [mul_comm] using (div_eq_iff hL.ne').mp g
    · intro e
      rw [e,mul_comm, mul_div_cancel_right₀ _ hL.ne',Real.sq_sqrt hp.le]
  rw [sphere_radius hp,ads_radius hp,h]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Positive-radius BPS support versus the actual Gaussian Hilbert-space null
test. The unbounded dual-giant branch is matched to a nonzero single-row operator,
not to infinitely many independent single-trace particle species. -/
theorem finite_rank_dictionary (r J : ℕ) (hJ : 0<J) :
    ((∃ s, SphereBPS ((J:ℝ)/(r+1)) s) ↔
      Gaussian.inner (Exterior.column (r+1) J) (Exterior.column (r+1) J)≠0) ∧
    ((∃ s, AdSBPS ((J:ℝ)/(r+1)) s) ∧
      0 < Giant.twoPoint (SymmetricRow.row (r+1) J)) := by
  obtain ⟨hcol,hrow⟩ := supports r J hJ
  rw [hcol,ne_eq,Gaussian.inner_self_zero_iff,Exterior.column_exclusion,not_lt]
  exact ⟨Iff.rfl,hrow,Giant.positive_row r J⟩

end AdS5CFT4.Protected.D3
#print axioms AdS5CFT4.Protected.D3.physical_radius
#print axioms AdS5CFT4.Protected.D3.finite_rank_dictionary
