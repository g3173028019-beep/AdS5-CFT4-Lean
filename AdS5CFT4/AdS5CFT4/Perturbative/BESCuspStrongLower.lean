import AdS5CFT4.Perturbative.BESCuspStrongForcing
/-! # Genuine strong-coupling lower bound for the full planar BES cusp.
Combine the exact actual even forcing norm estimate with the already
proved positive physical readout and variational coercivity. This is
uniform for every positive finite g and has a nonzero linear large-g
slope; it does not assume the strong-coupling asymptotic f(g)∼4g. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped InnerProductSpace BoundedContinuousFunction

theorem trial_coercive(g:ℝ)(q:H):2*g^2*‖q‖^2≤trialEnergy g q:=by
  unfold trialEnergy
  have A:0≤∫r,(1-4*g^2*evenMoment g q r)^2 ∂featureMeasure:=
    integral_nonneg fun _=>sq_nonneg _
  have B:=inverse_positive (opOdd g) (odd_positive g) q
  change 0≤⟪(DEquiv (opOdd g) (odd_positive g)).symm q,q⟫_ℝ at B
  linarith [mul_nonneg (show 0≤2*g^2 by positivity) B]

theorem physical_trial_readout(g:ℝ):
    trialEnergy g (physicalH g)=1/2-4*g^2*⟪evenForcing g,physicalH g⟫_ℝ:=by
  have E:=actual_positive_decomposition g (physicalH g) (physicalH_eq g)
  change pointRep g (physicalH g) 0=trialEnergy g (physicalH g) at E
  rw [←E,actual_zero_readout]

theorem physical_quadratic_lower {g:ℝ}(G:0 < g):
    3*π*(1/2-trialEnergy g (physicalH g))^2≤16*g*trialEnergy g (physicalH g):=by
  let f:=physicalH g
  let J:=trialEnergy g f
  let k:=evenForcing g
  have J0:J=1/2-4*g^2*⟪k,f⟫_ℝ:=physical_trial_readout g
  have V:2*g^2*‖f‖^2≤J:=trial_coercive g f
  have K:‖k‖^2≤2/(3*π*g):=evenForcing_strong_norm G
  have S:⟪k,f⟫_ℝ^2≤‖k‖^2*‖f‖^2:=by
    have H:=abs_real_inner_le_norm k f
    calc
      _= |⟪k,f⟫_ℝ|^2:=by rw [sq_abs]
      _≤(‖k‖*‖f‖)^2:=by gcongr
      _=_:=by ring
  have E:⟪k,f⟫_ℝ^2≤(2*‖f‖^2)/(3*π*g):=by
    have F:=mul_le_mul_of_nonneg_right K (sq_nonneg ‖f‖)
    exact S.trans (by simpa [div_mul_eq_mul_div] using F)
  have E0:= (le_div_iff₀ (show 0 < 3*π*g by positivity)).mp E
  have E1:3*π*g^3*⟪k,f⟫_ℝ^2≤J:=by
    have H:=mul_le_mul_of_nonneg_left E0 (sq_nonneg g)
    linarith only [H,V]
  have T:=mul_le_mul_of_nonneg_left E1 (show 0≤16*g by positivity)
  change 3*π*(1/2-J)^2≤16*g*J
  rw [show 1/2-J=4*g^2*⟪k,f⟫_ℝ by linarith [J0]]
  linarith only [T]

theorem actual_strong_linear_lower {g:ℝ}(G:0 < g):
    12*π*g^2/(16*g+3*π)≤cusp g:=by
  let J:=trialEnergy g (physicalH g)
  have T:3*π*(1/2-J)^2≤16*g*J:=physical_quadratic_lower G
  have N:0≤3*π*J^2:=by positivity
  have E:3*π/4≤(16*g+3*π)*J:=by nlinarith only [T,N]
  rw [minimized_cusp]
  change 12*π*g^2/(16*g+3*π)≤16*g^2*J
  apply (div_le_iff₀ (by positivity)).mpr
  have F:=mul_le_mul_of_nonneg_left E (show 0≤16*g^2 by positivity)
  linarith only [F]
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_strong_linear_lower
