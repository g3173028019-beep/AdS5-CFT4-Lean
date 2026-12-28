import AdS5CFT4.Perturbative.BESCuspPositiveReadout

/-! Actual symmetry of the two even/odd Gram integral operators,
including absolutely integrable cross-Fubini (not just the diagonal
Gram result). The inverse odd factor and the transformed coercive
middle operator are symmetric on the *actual* thermal Hilbert space.
The original ordered BES F is generally non-symmetric. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem kernel_cross_L1(k:Kernel)(f h:H):
    Integrable (fun p:ℝ×ℝ=>k.run p.1 p.2*f p.2*h p.1)
      (thermalMeasure.prod thermalMeasure):=by
  have A:Integrable (fun p:ℝ×ℝ=>‖h p.1‖*‖f p.2‖) (thermalMeasure.prod thermalMeasure):=
    (H_L1 h).norm.mul_prod (H_L1 f).norm
  apply (A.const_mul k.cap).mono'
    ((k.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).mul
      (Lp.aestronglyMeasurable h).comp_fst)
  apply ae_of_all _
  intro p
  change ‖k.run p.1 p.2*f p.2*h p.1‖≤k.cap*(‖h p.1‖*‖f p.2‖)
  rw [norm_mul,norm_mul,Real.norm_eq_abs (k.run p.1 p.2)]
  calc
    _≤k.cap*‖f p.2‖*‖h p.1‖:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (k.bound _ _) (norm_nonneg _)) (norm_nonneg _)
    _=_:=by ring

theorem kernel_inner_eval(k:Kernel)(f h:H):
    ⟪HOp k f,h⟫_ℝ=∫t,Happly k f t*h t ∂thermalMeasure:=by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [HOp_ae k f] with t T
  rw [T,Real.inner_apply]

theorem kernel_inner_symm(k:Kernel)(S:∀t s,k.run t s=k.run s t)(f h:H):
    ⟪HOp k f,h⟫_ℝ=⟪HOp k h,f⟫_ℝ:=by
  rw [kernel_inner_eval,kernel_inner_eval]
  unfold Happly
  simp_rw [←integral_mul_const]
  rw [integral_integral_swap (kernel_cross_L1 k f h)]
  apply integral_congr_ae
  apply ae_of_all _
  intro t
  apply integral_congr_ae
  apply ae_of_all _
  intro s
  change k.run s t*f t*h s=k.run t s*h s*f t
  rw [S s t]
  ring

theorem actual_even_symmetry(g:ℝ)(f h:H):
    ⟪opEven g f,h⟫_ℝ=⟪opEven g h,f⟫_ℝ:=by
  have A:opEven g f=(4*g^2)•HOp (evenKernel g) f:=rfl
  have B:opEven g h=(4*g^2)•HOp (evenKernel g) h:=rfl
  rw [A,B,real_inner_smul_left,real_inner_smul_left]
  rw [kernel_inner_symm (evenKernel g) (even_symm g)]

theorem actual_odd_symmetry(g:ℝ)(f h:H):
    ⟪opOdd g f,h⟫_ℝ=⟪opOdd g h,f⟫_ℝ:=by
  have A:opOdd g f=(4*g^2)•HOp (oddKernel g) f:=rfl
  have B:opOdd g h=(4*g^2)•HOp (oddKernel g) h:=rfl
  rw [A,B,real_inner_smul_left,real_inner_smul_left]
  apply congrArg (fun t:ℝ=>4*g^2*t)
  apply kernel_inner_symm (oddKernel g) _ f h
  intro t s
  change K1 g t s=K1 g s t
  unfold K1
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem D_symmetry(g:ℝ)(f h:H):
    ⟪DEquiv (opOdd g) (odd_positive g) f,h⟫_ℝ=
      ⟪DEquiv (opOdd g) (odd_positive g) h,f⟫_ℝ:=by
  rw [D_apply,D_apply,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    actual_odd_symmetry g f h,real_inner_comm f h]

theorem D_inverse_symmetry(g:ℝ)(f h:H):
    ⟪(DEquiv (opOdd g) (odd_positive g)).symm f,h⟫_ℝ=
      ⟪(DEquiv (opOdd g) (odd_positive g)).symm h,f⟫_ℝ:=by
  let D:=DEquiv (opOdd g) (odd_positive g)
  have E:=D_symmetry g (D.symm f) (D.symm h)
  change ⟪D (D.symm f),D.symm h⟫_ℝ=⟪D (D.symm h),D.symm f⟫_ℝ at E
  rw [D.apply_symm_apply,D.apply_symm_apply] at E
  change ⟪D.symm f,h⟫_ℝ=⟪D.symm h,f⟫_ℝ
  calc
    _=⟪h,D.symm f⟫_ℝ:=real_inner_comm _ _
    _=⟪f,D.symm h⟫_ℝ:=E.symm
    _=_:=real_inner_comm _ _

theorem actual_middle_symmetry(g:ℝ)(f h:H):
    ⟪middle (opEven g) (opOdd g) (odd_positive g) f,h⟫_ℝ=
    ⟪middle (opEven g) (opOdd g) (odd_positive g) h,f⟫_ℝ:=by
  change ⟪(DEquiv (opOdd g) (odd_positive g)).symm f+doubled (opEven g) f,h⟫_ℝ=
    ⟪(DEquiv (opOdd g) (odd_positive g)).symm h+doubled (opEven g) h,f⟫_ℝ
  rw [inner_add_left,inner_add_left,D_inverse_symmetry,doubled_eval,doubled_eval,
    inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    actual_even_symmetry g f h,real_inner_comm f h]

#print axioms kernel_inner_symm
#print axioms actual_middle_symmetry
end AdS5CFT4.Perturbative.BES.Cusp
