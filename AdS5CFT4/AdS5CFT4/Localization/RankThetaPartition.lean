import AdS5CFT4.Localization.RankThetaZeroExact
import AdS5CFT4.Localization.MassIntegrated
/-! # Complete finite-rank coupling-exact zero-instanton partition dictionary
Connect the previous genuine differentiated massive S⁴ partition operator
to the newly proved all-rank original signed theta axion average. Both
mass and coupling derivatives are actual source derivatives, not an
assumed finite perturbative expansion. The full charged instanton sum and
the four-point CFT localization Ward identification are separate inputs.
-/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.RankTheta
open MassModular MassIntegrated MassHessian JointHermite DGWRankLattice

theorem rho_eq{y:ℝ}(Y:0<y):rho y=1/(2*sqrt (π*y)):=by
  unfold rho
  rw [sqrt_mul (by norm_num:0≤(4:ℝ)),sqrt_mul pi_pos.le]
  norm_num
  ring

theorem actual_partition(n:ℕ){y:ℝ}(Y:0<y):
    y^2/4*deriv (deriv (fun u↦deriv (deriv (fun m↦log (Z (n+2) (rho u) m))) 0)) y=
      ∫x in (0:ℝ)..1,rankTheta (n+2) (IIBR4Lattice.point x y Y):=by
  rw [operator (n+2) Y,true_integral]
  change measuredJ n (rho y)=_
  rw [rho_eq Y,complete_zero_Fourier n Y]

#print axioms actual_partition
end AdS5CFT4.Localization.RankTheta
