import AdS5CFT4.Gauge.STUDiffusionMode
/-! Actual quadratic entropy balance for the selected projected
constitutive charge mode. The fixed-energy entropy quadratic
deficit uses the already derived physical chemical-force
susceptibility. This is a local linear hydrodynamic model, not
a nonlinear local entropy theorem for quantum SYM. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Moduli.STU Real
open scoped BigOperators

def deficit(K s D k:ℝ)(x u:Vec)(t z:ℝ):ℝ:=
    dot (chargeMode D k u t z) (betaMode K s D k x u t z)/2
def deficitFlux(K s T D k:ℝ)(x n σ u:Vec)(t z:ℝ):ℝ:=
    dot (betaMode K s D k x u t z) (currentMode K s T D k x n σ u t z)

theorem actual_deficit(K s D k:ℝ)(x u:Vec)(t z:ℝ):
    deficit K s D k x u t z=(envelope D k t*cos (k*z))^2*
      dot u (chargeSusceptibility K s x u)/2:=by
  unfold deficit
  rw [actual_betaMode]
  unfold chargeMode dot
  simp [Fin.sum_univ_three]
  ring
theorem actual_deficitFlux(K s T D k:ℝ)(x n σ u:Vec)(t z:ℝ):
    deficitFlux K s T D k x n σ u t z=T*k*(envelope D k t)^2*cos (k*z)*sin (k*z)*
      dot (chargeSusceptibility K s x u) (mobility n σ (chargeSusceptibility K s x u)):=by
  unfold deficitFlux
  rw [actual_betaMode]
  unfold currentMode dot
  simp [Fin.sum_univ_three]
  ring

theorem actual_deficit_t(K s D k:ℝ)(x u:Vec)(t z:ℝ):
    HasDerivAt (fun t=>deficit K s D k x u t z)
      (-D*k^2*(envelope D k t*cos (k*z))^2*dot u (chargeSusceptibility K s x u)) t:=by
  simp_rw [actual_deficit]
  apply ((((envelope_jet D k t).mul_const (cos (k*z))).pow 2).mul_const
    (dot u (chargeSusceptibility K s x u))).div_const 2 |>.congr_deriv
  ring

theorem actual_deficitFlux_z(K s T D k:ℝ)(x n σ u:Vec)(t z:ℝ):
    HasDerivAt (fun z=>deficitFlux K s T D k x n σ u t z)
      (T*k^2*(envelope D k t)^2*(cos (k*z)^2-sin (k*z)^2)*
      dot (chargeSusceptibility K s x u) (mobility n σ (chargeSusceptibility K s x u))) z:=by
  simp_rw [actual_deficitFlux]
  have F:=(((cos_jet k z).const_mul (T*k*(envelope D k t)^2)).fun_mul (sin_jet k z)).mul_const
    (dot (chargeSusceptibility K s x u) (mobility n σ (chargeSusceptibility K s x u)))
  apply F.congr_deriv
  ring

theorem mode_eigen_power(K s T D:ℝ)(x n σ u:Vec)
    (eig:diffusionOp K s T x n σ u=fun i=>D*u i):
    D*dot u (chargeSusceptibility K s x u)=
      T*dot (chargeSusceptibility K s x u) (mobility n σ (chargeSusceptibility K s x u)):=by
  unfold dot
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have H:=congrFun eig i
  change T*mobility n σ (chargeSusceptibility K s x u) i=D*u i at H
  linear_combination -(chargeSusceptibility K s x u i)*H

theorem actual_entropy_balance(K s T D k:ℝ)(x n σ u:Vec)(t z:ℝ)
    (eig:diffusionOp K s T x n σ u=fun i=>D*u i):
    -deriv (fun t=>deficit K s D k x u t z) t-
       deriv (fun z=>deficitFlux K s T D k x n σ u t z) z=
       T*k^2*(envelope D k t*sin (k*z))^2*
        (∑i:Fin 3,σ i*(project n (chargeSusceptibility K s x u) i)^2):=by
  rw [(actual_deficit_t K s D k x u t z).deriv,
    (actual_deficitFlux_z K s T D k x n σ u t z).deriv,←mobility_power]
  linear_combination k^2*(envelope D k t*cos (k*z))^2*mode_eigen_power K s T D x n σ u eig

theorem actual_entropy_nonnegative {K s T D k:ℝ}(tp:0<T)(x n σ u:Vec)
    (hσ:∀i,0<σ i)(t z:ℝ)(eig:diffusionOp K s T x n σ u=fun i=>D*u i):
    0≤ -deriv (fun t=>deficit K s D k x u t z) t-
       deriv (fun z=>deficitFlux K s T D k x n σ u t z) z:=by
  rw [actual_entropy_balance K s T D k x n σ u t z eig]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _=>mul_nonneg (hσ i).le (sq_nonneg _)))
#print axioms actual_deficit_t
#print axioms actual_deficitFlux_z
#print axioms actual_entropy_balance
#print axioms actual_entropy_nonnegative
end AdS5CFT4.Gauge.STUDC
