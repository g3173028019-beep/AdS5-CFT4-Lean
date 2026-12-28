import AdS5CFT4.SUSY.LongAtomic2222
import AdS5CFT4.SUSY.PhysicalFourPoints

/-! # The physical regular long block, including coincident cross-ratios
The bare quotient on the diagonal would be zero by field division. Use the
proved analytic divided difference for the real diagonal, bootstrap sum
rules and the invariant function of actual four spacetime points. -/
noncomputable section
namespace AdS5CFT4.SUSY.Long2222
open AdS5CFT4.SUSY.Blocks Filter
open scoped Topology

def regularAtomic (d:ℂ) (ℓ:ℕ) (x y:ℂ) :=
  diagonalBlock (seed 0 0 (high (d+4) ℓ)) (seed 0 0 (low (d+4) ℓ)) x y/(x*y)^2

theorem regular_off (d:ℂ) (ℓ:ℕ) {x y:ℂ} (ne:x≠y) :
    regularAtomic d ℓ x y=atomic d ℓ x y := by
  unfold regularAtomic atomic dolanOsborn; rw [diagonal_off _ _ ne]

theorem regular_symmetric (d:ℂ) (ℓ:ℕ) (x y:ℂ) :
    regularAtomic d ℓ x y=regularAtomic d ℓ y x := by
  unfold regularAtomic; rw [diagonal_symmetry _ _ x y,mul_comm x y]

theorem regular_holo {d:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) {x y:ℂ}
    (X:InPatch x) (ny:y≠0) : AnalyticAt ℂ (fun t↦regularAtomic d ℓ t y) x := by
  obtain ⟨h,l⟩:=lower_params bound
  have H:=diagonal_holomorphic y (seed_analytic 0 0 _ h X) (seed_analytic 0 0 _ l X)
  have D:AnalyticAt ℂ (fun t:ℂ ↦ (t*y)^2) x := by fun_prop
  exact H.div D (pow_ne_zero _ (mul_ne_zero (Complex.slitPlane_ne_zero X.2) ny))

theorem regular_diagonal {d:ℝ} {ℓ:ℕ} (bound:(ℓ:ℝ)+2<d) {y:ℂ} (Y:InPatch y) :
    Tendsto (fun x ↦ atomic d ℓ x y) (𝓝[≠] y) (𝓝 (regularAtomic d ℓ y y)) := by
  apply ((regular_holo bound Y (Complex.slitPlane_ne_zero Y.2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using regular_off _ _ hz

theorem four_point {q:AdS5CFT4.SUSY.CrossRatios.Quad} {z w:ℂ}
    (r:AdS5CFT4.SUSY.CrossRatios.roots (AdS5CFT4.SUSY.CrossRatios.U q:ℂ)
      (AdS5CFT4.SUSY.CrossRatios.V q:ℂ) z w) (d:ℂ) (ℓ:ℕ) :
    regularAtomic d ℓ z w=AdS5CFT4.SUSY.CrossRatios.fourPoint 0 0 (d+4) ℓ q/(z*w)^2 := by
  rw [AdS5CFT4.SUSY.CrossRatios.fourPoint_at r];rfl

#print axioms regular_diagonal
#print axioms four_point
end AdS5CFT4.SUSY.Long2222
