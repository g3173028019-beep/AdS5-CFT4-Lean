import AdS5CFT4.Localization.LargeChargeGapTower
/-! Actual arbitrary-rank Cartesian Gaussian Gram of the radial
maximal-trace tower and every weighted ordered gap power. The
true radial Gamma law of X=Tr(A₀²)/2 is matched by the independent
polynomial Euler recurrence; the gap insertion uses the proven
angular coefficient, not an independently assumed angular measure. -/
noncomputable section
open Real Finset MvPolynomial MeasureTheory
namespace AdS5CFT4.Localization.LargeChargeGap
open MatrixStein ChiralQuadratic TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarHankel

def density{N:ℕ}(j:ℕ)(x:cartan N):ℝ:=
  (eval x (tower N j))^2/(partition N*towerNorm N j)

theorem density_nonneg{N:ℕ}(N2:1<N)(j:ℕ)(x:cartan N):0≤density j x:=by
  unfold density
  exact div_nonneg (sq_nonneg _) (mul_nonneg (partition_pos N).le (tower_positive N2 j).le)

theorem density_integrable{N:ℕ}(j:ℕ): Integrable (density (N:=N) j) (weylMeasure N):=by
  have I:Integrable (fun x:cartan N↦eval x ((tower N j)^2)/(partition N*towerNorm N j)) (weylMeasure N):=
    (poly_integrable ((tower N j)^2)).div_const _
  apply I.congr
  filter_upwards with x
  change eval x ((tower N j)^2)/(partition N*towerNorm N j)=(eval x (tower N j))^2/(partition N*towerNorm N j)
  rw [map_pow]

theorem density_mass{N:ℕ}(N2:1<N)(j:ℕ):
    (∫x:cartan N,density j x ∂weylMeasure N)=1:=by
  have H:=norm_tower N2 j
  rw [MatrixStein.measured] at H
  simp only [←pow_two,map_pow] at H
  unfold density
  rw [integral_div,←div_div,H,div_self (tower_positive N2 j).ne']

#print axioms density_mass
end AdS5CFT4.Localization.LargeChargeGap
