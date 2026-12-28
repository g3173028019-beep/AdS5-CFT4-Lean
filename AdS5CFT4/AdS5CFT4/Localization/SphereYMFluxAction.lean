import AdS5CFT4.Localization.SphereYMHeatAlternant
import AdS5CFT4.Localization.SphereYMFluxPolynomial

/-! Universal exact nonzero-flux Gaussian exponent for the actual
compact sphere heat Fourier coefficients, with finite polynomial
prefactor and lattice-offset phase. -/
noncomputable section
open MeasureTheory Real Complex Polynomial Finset
open scoped FourierTransform SchwartzMap
namespace AdS5CFT4.Localization.SphereYMHeat

def fluxAction {N : ℕ} (A : ℝ) (k : Lattice N) : ℝ :=
  fluxA A * ∑ i,(k i:ℝ)^2

def fluxPhase {N : ℕ} (u : cartan N) (k : Lattice N) : ℂ :=
  ∏ i,AddCircle.fourier (k i) (u i:UnitAddCircle)

theorem phase_unit {N : ℕ} (u : cartan N) (k : Lattice N) : ‖fluxPhase u k‖=1 := by
  simp only [fluxPhase,norm_prod,AddCircle.fourier_apply,Circle.norm_coe,prod_const_one]

theorem flux_nonneg {N : ℕ} {A : ℝ} (hA : 0<A) (k : Lattice N) :
    0≤fluxAction A k := by unfold fluxAction fluxA;positivity

theorem flux_pos {N : ℕ} {A : ℝ} (hA : 0<A) {k : Lattice N} (H : k≠0) :
    0<fluxAction A k := by
  unfold fluxAction fluxA
  apply mul_pos (by positivity)
  have E : ∃ i,k i≠0 := by by_contra! C;exact H (funext C)
  obtain ⟨i,I⟩:=E
  exact (sq_pos_of_ne_zero (show (k i:ℝ)≠0 by exact_mod_cast I)).trans_le
    (single_le_sum (fun i _ ↦ sq_nonneg (k i:ℝ)) (mem_univ i))

theorem exponential_factor {N : ℕ} {A : ℝ} (hA : 0<A) (r s : cartan N) :
    ∃ Q : Perm N → Perm N → Fin N → ℂ[X], ∀ (u : cartan N) (k : Lattice N),
      dualCell hA r s u k = (Real.exp (-fluxAction A k):ℂ) * fluxPhase u k *
        (∑ p : Perm N, ∑ q : Perm N, signPair p q *
          ∏ i,(Q p q i).eval ((k i:ℤ):ℂ)) := by
  choose Q HQ using fun p q i ↦ flux_polynomial hA (rowPoly r s p q i)
  refine ⟨Q,fun u k ↦ ?_⟩
  unfold dualCell fluxPhase fluxAction
  simp_rw [HQ,ofReal_intCast]
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro p _
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro q _
  simp only [Finset.prod_mul_distrib,←ofReal_prod,←Real.exp_sum,←Finset.mul_sum]
  simp only [neg_mul]
  ring

theorem physical_flux_action {N : ℕ} (k : Lattice N) {g A : ℝ} (hg : 0<g) (hA : 0<A) :
    fluxAction (g*A/2) k=2*π^2/(g*A)*(∑ i,(k i:ℝ)^2) := by
  unfold fluxAction fluxA
  field_simp

#print axioms exponential_factor
#print axioms physical_flux_action
end AdS5CFT4.Localization.SphereYMHeat
