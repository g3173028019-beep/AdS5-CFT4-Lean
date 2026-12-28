import AdS5CFT4.Perturbative.BESCuspSymmetricMiddle
import AdS5CFT4.Perturbative.BESCuspPhysicalEnvelope

/-! A genuine variational principle for the specified planar BES
high-spin cusp at arbitrary real finite coupling. The trial energy is
the real thermal Bessel-feature residual plus the actual inverse odd
operator quadratic form. Physical solution attains the unique global
minimum for g≠0, with a quantitative coercive gap for every trial.
No asserted variational formulation of all-sector finite-N SYM. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped InnerProductSpace BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

def trialEnergy(g:ℝ)(f:H):ℝ:=
  (∫r,(1-4*g^2*evenMoment g f r)^2 ∂featureMeasure)+
    2*g^2*⟪(DEquiv (opOdd g) (odd_positive g)).symm f,f⟫_ℝ+
    2*g^2*‖f‖^2

theorem middle_gram_expansion(g:ℝ)(f:H):
    ⟪middle (opEven g) (opOdd g) (odd_positive g) f,f⟫_ℝ=
      ⟪(DEquiv (opOdd g) (odd_positive g)).symm f,f⟫_ℝ+‖f‖^2+
        8*g^2*⟪HOp (evenKernel g) f,f⟫_ℝ:=by
  have A:opEven g f=(4*g^2)•HOp (evenKernel g) f:=rfl
  change ⟪(DEquiv (opOdd g) (odd_positive g)).symm f+doubled (opEven g) f,f⟫_ℝ=_
  rw [inner_add_left,doubled_eval,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,A,real_inner_smul_left]
  ring

theorem actual_trial_quadratic(g:ℝ)(f:H):
    trialEnergy g f=1/2-8*g^2*⟪evenForcing g,f⟫_ℝ+
      2*g^2*⟪middle (opEven g) (opOdd g) (odd_positive g) f,f⟫_ℝ:=by
  unfold trialEnergy
  rw [literal_residual,middle_gram_expansion]
  ring

/-- True quadratic excess relative to the solution of the original
physical equation. The arbitrary trial h is never a solution premise. -/
theorem actual_trial_gap(g:ℝ)(f h:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    trialEnergy g (f+h)-trialEnergy g f=
      2*g^2*⟪middle (opEven g) (opOdd g) (odd_positive g) h,h⟫_ℝ:=by
  let M:=middle (opEven g) (opOdd g) (odd_positive g)
  have E: M f=(2:ℝ)•evenForcing g:=actual_middle_equation g f F
  have S:⟪M h,f⟫_ℝ=⟪M f,h⟫_ℝ:=actual_middle_symmetry g h f
  have C:⟪M f,h⟫_ℝ=2*⟪evenForcing g,h⟫_ℝ:=by rw [E,real_inner_smul_left]
  rw [actual_trial_quadratic,actual_trial_quadratic]
  change 1/2-8*g^2*⟪evenForcing g,f+h⟫_ℝ+2*g^2*⟪M (f+h),f+h⟫_ℝ-
    (1/2-8*g^2*⟪evenForcing g,f⟫_ℝ+2*g^2*⟪M f,f⟫_ℝ)=_
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,inner_add_right,S,C]
  ring

theorem actual_variational_bound(g:ℝ)(f q:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    trialEnergy g f+2*g^2*‖q-f‖^2≤trialEnergy g q:=by
  have E:=actual_trial_gap g f (q-f) F
  rw [show f+(q-f)=q by abel] at E
  have C:=middle_coercive (opEven g) (opOdd g) (even_positive g) (odd_positive g) (q-f)
  have D:=mul_le_mul_of_nonneg_left C (show 0≤2*g^2 by positivity)
  linarith

theorem physical_minimizer(g:ℝ)(G:g≠0)(f:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    ∀ q:H,q≠f→trialEnergy g f<trialEnergy g q:=by
  intro q Q
  have E:=actual_variational_bound g f q F
  have N:0<‖q-f‖:=norm_pos_iff.mpr (sub_ne_zero.mpr Q)
  have T:0<2*g^2*‖q-f‖^2:=mul_pos (by positivity) (by positivity)
  linarith

def physicalH(g:ℝ):H:=BtoH (physicalQuotient g)

theorem physicalH_eq(g:ℝ):
    physicalH g+(4*g^2)•HOp (fullKernel g) (physicalH g)=weightedForcing g:=
  BCF_solution_lifts g (physicalQuotient g) (physicalQuotient_spec g)

theorem minimized_cusp(g:ℝ):cusp g=16*g^2*trialEnergy g (physicalH g):=by
  unfold cusp
  congr 1
  have E:physicalQuotient g 0=pointRep g (physicalH g) 0:=by
    rw [physicalQuotient_spec]
    change _=Kfull g 0 0-4*g^2*Happly (fullKernel g) (BtoH (physicalQuotient g)) 0
    rw [Happly_BCF]
  rw [E,actual_positive_decomposition g (physicalH g) (physicalH_eq g)]
  rfl

theorem physical_variational_bound(g:ℝ)(q:H):
    cusp g+32*g^4*‖q-physicalH g‖^2≤16*g^2*trialEnergy g q:=by
  have H:=actual_variational_bound g (physicalH g) q (physicalH_eq g)
  have T:=mul_le_mul_of_nonneg_left H (show 0≤16*g^2 by positivity)
  rw [minimized_cusp]
  linarith only [T]

#print axioms actual_trial_gap
#print axioms physical_minimizer
#print axioms physical_variational_bound
end AdS5CFT4.Perturbative.BES.Cusp
