import AdS5CFT4.Perturbative.BESCuspResidualGram

/-! True finite-g strict positivity and weak-coupling upper envelope
for the physical high-spin BES cusp, from the ordered operator
factorization and real Bessel feature residual. The non-symmetric
dressing kernel is not incorrectly treated as a positive operator.
The original planar BES equation/normalization are physical inputs,
no strong-coupling asymptotics or all-length finite-volume claim. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped InnerProductSpace BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false

theorem middle_inner_identity(g:ℝ)(f:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    ⟪(DEquiv (opOdd g) (odd_positive g)).symm f,f⟫_ℝ+‖f‖^2+
      8*g^2*⟪HOp (evenKernel g) f,f⟫_ℝ=2*⟪evenForcing g,f⟫_ℝ:=by
  have E:=congrArg (fun x:H=>⟪x,f⟫_ℝ) (actual_middle_equation g f F)
  change ⟪(DEquiv (opOdd g) (odd_positive g)).symm f+doubled (opEven g) f,f⟫_ℝ=
    ⟪(2:ℝ)•evenForcing g,f⟫_ℝ at E
  rw [inner_add_left,doubled_eval,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq] at E
  have EE:⟪opEven g f,f⟫_ℝ=(4*g^2)*⟪HOp (evenKernel g) f,f⟫_ℝ:=by
    have S:opEven g f=(4*g^2)•HOp (evenKernel g) f:=rfl
    rw [S,real_inner_smul_left]
  rw [EE] at E
  linarith

/-- A true positive decomposition of the physical original scalar
readout: squared feature residual plus a nonnegative resolvent term
and a strictly coercive term. -/
theorem actual_positive_decomposition(g:ℝ)(f:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    pointRep g f 0=(∫r,(1-4*g^2*evenMoment g f r)^2 ∂featureMeasure)+
      2*g^2*⟪(DEquiv (opOdd g) (odd_positive g)).symm f,f⟫_ℝ+
      2*g^2*‖f‖^2:=by
  rw [actual_zero_readout,literal_residual]
  have E:=middle_inner_identity g f F
  linear_combination -(2*g^2)*E

theorem actual_zero_positive(g:ℝ)(f:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    0<pointRep g f 0:=by
  by_cases G:g=0
  · rw [actual_zero_readout,G]
    norm_num
  by_cases H:f=0
  · rw [actual_zero_readout,H,inner_zero_right]
    norm_num
  rw [actual_positive_decomposition g f F]
  have A:0≤∫r,(1-4*g^2*evenMoment g f r)^2 ∂featureMeasure:=
    integral_nonneg (fun _=>sq_nonneg _)
  have B:=inverse_positive (opOdd g) (odd_positive g) f
  change 0≤⟪(DEquiv (opOdd g) (odd_positive g)).symm f,f⟫_ℝ at B
  have C:0≤2*g^2*⟪(DEquiv (opOdd g) (odd_positive g)).symm f,f⟫_ℝ:=mul_nonneg (by positivity) B
  have D:0<2*g^2*‖f‖^2:=mul_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr H))
  linarith

theorem actual_zero_upper(g:ℝ)(f:H)
    (F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g):
    pointRep g f 0≤1/2:=by
  have E:=middle_coercive (opEven g) (opOdd g) (even_positive g) (odd_positive g) f
  rw [actual_middle_equation g f F,real_inner_smul_left] at E
  have I:0≤⟪evenForcing g,f⟫_ℝ:=by linarith [sq_nonneg ‖f‖]
  rw [actual_zero_readout]
  linarith [mul_nonneg (show 0≤4*g^2 by positivity) I]

theorem actual_BCF_readout(g:ℝ)(b:B)
    (S:∀t:ℝ,b t=Kfull g t 0-4*g^2*thermalApply (fullKernel g) b t):
    0<b 0 ∧ b 0≤1/2:=by
  let f:=BtoH b
  have F:f+(4*g^2)•HOp (fullKernel g) f=weightedForcing g:=BCF_solution_lifts g b S
  have E:b 0=pointRep g f 0:=by
    rw [S]
    change _=Kfull g 0 0-4*g^2*Happly (fullKernel g) (BtoH b) 0
    rw [Happly_BCF]
  rw [E]
  exact ⟨actual_zero_positive g f F,actual_zero_upper g f F⟩

theorem physical_cusp_envelope(g:ℝ)(G:g≠0)(b:B)
    (S:∀t:ℝ,b t=Kfull g t 0-4*g^2*thermalApply (fullKernel g) b t):
    0<16*g^2*b 0 ∧ 16*g^2*b 0≤8*g^2:=by
  obtain ⟨P,Q⟩:=actual_BCF_readout g b S
  refine ⟨mul_pos (by positivity) P,?_⟩
  exact (mul_le_mul_of_nonneg_left Q (by positivity:0≤16*g^2)).trans_eq (by ring)

#print axioms actual_positive_decomposition
#print axioms actual_BCF_readout
#print axioms physical_cusp_envelope
end AdS5CFT4.Perturbative.BES.Cusp
