import AdS5CFT4.Perturbative.BESDHMChordLipschitz

/-! Actual Cauchy integral of the constant mode on each side of
the oriented DHM circle. The sign is fixed by the existing exterior
kernel z/(x−z): exterior zero, interior minus one. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter
open scoped Interval

theorem circular_cont(n:ℕ):Continuous (circular n):=by unfold circular;fun_prop

theorem circular_integral_zero(n:ℕ)(N:0<n):
    (∫θ,circular n θ ∂fullAngle)=0:=by
  have C:=circular_cont n
  have N0:(n:ℂ)*I≠0:=mul_ne_zero (by exact_mod_cast N.ne') I_ne_zero
  have J(θ:ℝ):HasDerivAt (fun t=>circular n t / ((n:ℂ)*I)) (circular n θ) θ:=by
    have D:HasDerivAt (fun t:ℝ=>((n:ℝ)*t:ℝ) : ℝ→ℝ) (n:ℝ) θ:=by
      simpa using (hasDerivAt_id θ).const_mul (n:ℝ)
    have E:=((D.ofReal_comp).mul_const I).cexp
    have F:=E.div_const ((n:ℂ)*I)
    convert F using 1
    · funext t
      unfold circular
      rfl
    · unfold circular
      field_simp [N0]
      <;>simp [id_eq,mul_comm]
  have P:circular n (2*π)=1:=by
    unfold circular
    push_cast
    rw [show (n:ℂ)*(2*(π:ℂ))*I=(n:ℂ)*(2*(π:ℂ)*I) by ring,
      Complex.exp_natCast_mul,Complex.exp_two_pi_mul_I,one_pow]
  change (∫θ,circular n θ ∂volume.restrict (Ioc 0 (2*π)))=0
  rw [←intervalIntegral.integral_of_le (by positivity:0≤2*π),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>J θ) (C.intervalIntegrable _ _),P]
  simp [circular]

theorem exteriorKernel_cont_of_ne(x:ℂ)(X:‖x‖≠1):Continuous (exteriorKernel x):=by
  unfold exteriorKernel
  apply (circular_cont 1).div (continuous_const.sub (circular_cont 1))
  intro t H
  apply X
  rw [sub_eq_zero.mp H,circular_norm]

theorem actual_kernel_constant_exterior(x:ℂ)(X:1<‖x‖):
    (∫θ,exteriorKernel x θ ∂fullAngle)=0:=by
  have L(n:ℕ):Integrable (fun θ=>exteriorMode x θ n) fullAngle:=
    (integrable_const ((1/‖x‖)^(n+1))).mono'
      ((circular_cont (n+1)).div_const _).aestronglyMeasurable
      (ae_of_all _ (fun θ=>(exterior_mode_norm x θ n).le))
  have S:Summable (fun n:ℕ=>∫θ,‖exteriorMode x θ n‖ ∂fullAngle):=by
    simp_rw [exterior_mode_norm,integral_const,smul_eq_mul,pow_succ]
    exact ((summable_geometric_of_lt_one (mode_radius x X).1 (mode_radius x X).2).mul_right _).mul_left _
  have H:=hasSum_integral_of_summable_integral_norm L S
  have E:(fun θ=>∑'n,exteriorMode x θ n)=exteriorKernel x:=
    funext (fun θ=>(exterior_geometric x X θ).tsum_eq)
  rw [E] at H
  have Z(n:ℕ):(∫θ,exteriorMode x θ n ∂fullAngle)=0:=by
    unfold exteriorMode
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const,circular_integral_zero _ (by omega),zero_mul]
  simp_rw [Z] at H
  exact H.unique (hasSum_zero)

theorem circular_inv_reflect(θ:ℝ):circular 1 (2*π-θ)=(circular 1 θ)⁻¹:=by
  unfold circular
  push_cast
  simp only [one_mul]
  rw [sub_mul,Complex.exp_sub,Complex.exp_two_pi_mul_I,one_div]

theorem kernel_reciprocal(x z:ℂ)(X:x≠0)(Z:z≠0)(N:x-z≠0):
    z/(x-z)+z⁻¹/(x⁻¹-z⁻¹)= -1:=by
  have M:x⁻¹-z⁻¹≠0:=fun H=>N (sub_eq_zero.mpr (inv_injective (sub_eq_zero.mp H)))
  field_simp [X,Z,N,M,sub_ne_zero.mpr (sub_ne_zero.mp N).symm]
  <;>ring

theorem actual_kernel_constant_interior(x:ℂ)(X:0<‖x‖)(Y:‖x‖<1):
    (∫θ,exteriorKernel x θ ∂fullAngle)=-(2*(π:ℂ)):=by
  have A:x≠0:=norm_pos_iff.mp X
  have B:1<‖x⁻¹‖:=by rw [norm_inv];exact (one_lt_inv₀ X).mpr Y
  have F:Continuous (exteriorKernel x):=exteriorKernel_cont_of_ne x Y.ne
  have G:Continuous (exteriorKernel x⁻¹):=exteriorKernel_cont_of_ne _ B.ne'
  have E(θ:ℝ):exteriorKernel x θ+exteriorKernel x⁻¹ (2*π-θ)= -1:=by
    unfold exteriorKernel
    rw [circular_inv_reflect]
    refine kernel_reciprocal x _ A (by rw [←norm_ne_zero_iff,circular_norm];norm_num) ?_
    intro H
    apply Y.ne
    rw [sub_eq_zero.mp H,circular_norm]
  have R:(∫θ,exteriorKernel x⁻¹ (2*π-θ) ∂fullAngle)=
      ∫θ,exteriorKernel x⁻¹ θ ∂fullAngle:=by
    change (∫θ,exteriorKernel x⁻¹ (2*π-θ) ∂volume.restrict (Ioc 0 (2*π)))=_
    rw [←intervalIntegral.integral_of_le (by positivity:0≤2*π)]
    change _=∫θ,exteriorKernel x⁻¹ θ ∂volume.restrict (Ioc 0 (2*π))
    rw [←intervalIntegral.integral_of_le (by positivity:0≤2*π)]
    convert intervalIntegral.integral_comp_sub_left (a:=0) (b:=2*π) (exteriorKernel x⁻¹) (2*π) using 2 <;> ring
  have P:(∫θ,exteriorKernel x θ+exteriorKernel x⁻¹ (2*π-θ) ∂fullAngle)=∫_θ:ℝ,-(1:ℂ) ∂fullAngle:=
    integral_congr_ae (ae_of_all _ E)
  have R1:Integrable (exteriorKernel x) fullAngle:=F.integrableOn_Ioc
  have R2:Integrable (fun θ=>exteriorKernel x⁻¹ (2*π-θ)) fullAngle:=
    (G.comp (by fun_prop)).integrableOn_Ioc
  rw [integral_add R1 R2,R,actual_kernel_constant_exterior _ B,add_zero,integral_const] at P
  have M:fullAngle.real univ=2*π:=by simp [fullAngle,Measure.real,Real.volume_Ioc,pi_pos.le]
  rw [M] at P
  rw [P]
  simp [Algebra.smul_def]

#print axioms actual_kernel_constant_exterior
#print axioms actual_kernel_constant_interior
end AdS5CFT4.Perturbative.BES
