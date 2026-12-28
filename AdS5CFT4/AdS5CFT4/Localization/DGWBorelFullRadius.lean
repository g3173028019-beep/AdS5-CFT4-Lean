import AdS5CFT4.Localization.DGWBorelFullTransform
import AdS5CFT4.Localization.DGWBorelRadius
/-! Sharp radius of the complete actual perturbative Borel–Leroy
transform, not just of one row. The positive Matsubara sum cannot
cancel the exact large-order nearest-pole coefficient. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWBorelAllOrder
open DGWRankPolynomial MassKernel

theorem zeta_one_le(k:ℕ):1≤moment (2*(k+1)+1):=by
  unfold moment
  have H:Summable (fun j↦1/(p j)^(2*(k+1)+1)):=sum_moment (by omega)
  have A:=H.le_tsum 0 (fun j _↦by have:=p_pos j;positivity)
  simpa [p] using A

theorem full_radius {n:ℕ}(N:2≤n)(t:ℝ):
    Summable (fun k↦leroyCoeff n k*t^(k+1))↔ |t|<1:=by
  constructor
  · intro H
    by_contra E
    have A:Summable (fun k:ℕ↦|TaylorCoeff n (k+1)*t^(k+1)|):=by
      apply H.norm.of_nonneg_of_le (fun _↦abs_nonneg _)
      intro k
      rw [Real.norm_eq_abs,leroyCoeff,show (TaylorCoeff n (k+1)*moment (2*(k+1)+1)*t^(k+1))=
        (TaylorCoeff n (k+1)*t^(k+1))*moment (2*(k+1)+1) by ring,abs_mul,
        abs_of_nonneg ((zero_le_one' ℝ).trans (zeta_one_le k))]
      exact le_mul_of_one_le_right (abs_nonneg _) (zeta_one_le k)
    have B:Summable (fun k:ℕ↦TaylorCoeff n (k+1)*t^(k+1)):=.of_norm (by simpa only [Real.norm_eq_abs] using A)
    exact no_B_series_outside N (le_of_not_gt E) ((summable_nat_add_iff 1).1 B)
  · intro T;exact (full_B_series N T).summable

#print axioms full_radius
end AdS5CFT4.Localization.DGWBorelAllOrder
