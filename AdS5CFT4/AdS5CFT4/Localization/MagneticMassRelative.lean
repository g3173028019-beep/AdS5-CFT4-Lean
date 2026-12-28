import AdS5CFT4.Localization.MagneticMassLogHessian
import AdS5CFT4.Localization.MassPerturbation
/-! # Actual relative perturbative mass-Hessian of the localized loop
The magnetic log partition is compared to the independently measured
ordinary sphere log partition. Common mass-independent constants and
the common Barnes entire quadratic term cancel. The integrated Ward
observable may have additional convention-dependent normalization. -/
open Real MeasureTheory Finset Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MagneticMassMeasure
open HalfShiftBarnes MagneticMassRoot

theorem neutral_kernel(y:ℝ):kernel 0 y=MassKernel.kernel y/2:=by
  have E(j:ℕ):mode j 0 y=MassKernel.curvature j y/2:=by
    have P:=MassKernel.p_pos j
    have D:0<(MassKernel.p j)^2+y^2:=by positivity
    unfold mode MassKernel.curvature
    simp only [add_zero]
    field_simp
    <;> ring
  unfold kernel MassKernel.kernel
  simp_rw [E]
  rw [tsum_div_const]

theorem neutral_pair(y:ℝ):insertPair false y=2*MassKernel.kernel y:=by
  simp only [insertPair,shift,Bool.false_eq_true,ite_false,neg_zero,add_zero,neutral_kernel]
  ring

theorem magnetic_log_deriv_at{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1):
    DifferentiableAt ℝ (deriv (fun m↦log (Z a s m))) 0:=by
  have M:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D:=dZ a H M
  have P:Z a s 0≠0:=by rw [Z_zero];exact (denominator_pos a H).ne'
  have E:deriv (fun m↦log (Z a s m))=ᶠ[𝓝 0](fun m↦Z1 a s m/Z a s m):=by
    filter_upwards [Ioo_mem_nhds M.1 M.2,D.continuousAt.eventually_ne P] with m A B
    exact ((dZ a H A).log B).deriv
  exact (((integral_d1 a H).fun_div D P).congr_of_eventuallyEq E).differentiableAt

theorem sphere_log_deriv_at(N:ℕ)(s:ℝ):
    DifferentiableAt ℝ (deriv (fun m↦log (MassHessian.Z N s m))) 0:=by
  have M:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D:=MassHessian.dZ N s M
  have P:MassHessian.Z N s 0≠0:=by rw [MassHessian.Z_zero];exact (partition_pos N).ne'
  have E:deriv (fun m↦log (MassHessian.Z N s m))=ᶠ[𝓝 0](fun m↦MassHessian.Z1 N s m/MassHessian.Z N s m):=by
    filter_upwards [Ioo_mem_nhds M.1 M.2,D.continuousAt.eventually_ne P] with m A B
    exact ((MassHessian.dZ N s A).log B).deriv
  exact (((MassHessian.integral_d1 N s).fun_div D P).congr_of_eventuallyEq E).differentiableAt

theorem relative_log_hessian{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1):
    deriv (deriv (fun m↦log (Z a s m/MassHessian.Z N s m))) 0=
      measured a s-MassHessian.response N s:=by
  have M:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D:=dZ a H M
  have D0:=MassHessian.dZ N s M
  have P:Z a s 0≠0:=by rw [Z_zero];exact (denominator_pos a H).ne'
  have P0:MassHessian.Z N s 0≠0:=by rw [MassHessian.Z_zero];exact (partition_pos N).ne'
  have E:(fun m↦log (Z a s m/MassHessian.Z N s m))=ᶠ[𝓝 0]
      (fun m↦log (Z a s m)-log (MassHessian.Z N s m)):=by
    filter_upwards [D.continuousAt.eventually_ne P,D0.continuousAt.eventually_ne P0] with m Q R
    exact log_div Q R
  have J:deriv (fun m↦log (Z a s m)-log (MassHessian.Z N s m))=ᶠ[𝓝 0]
      (fun m↦deriv (fun z↦log (Z a s z)) m-deriv (fun z↦log (MassHessian.Z N s z)) m):=by
    filter_upwards [Ioo_mem_nhds M.1 M.2,D.continuousAt.eventually_ne P,D0.continuousAt.eventually_ne P0] with m S Q R
    exact deriv_fun_sub ((dZ a H S).log Q).differentiableAt ((MassHessian.dZ N s S).log R).differentiableAt
  rw [E.deriv.deriv_eq,J.deriv_eq,deriv_fun_sub (magnetic_log_deriv_at a H) (sphere_log_deriv_at N s),
    actual_log_hessian a H,MassHessian.log_mass_hessian]

theorem ordinary_weak_abs(N:ℕ):Tendsto (MassHessian.response N) (𝓝 0) (𝓝 0):=by
  have T:Tendsto (fun s:ℝ↦6*s^2*MassKernel.moment 3*MassPairs.P N 2) (𝓝 0) (𝓝 0):=by
    have A:Continuous (fun s:ℝ↦6*s^2*MassKernel.moment 3*MassPairs.P N 2):=by fun_prop
    simpa using A.continuousAt.tendsto (x:=0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
  · exact Eventually.of_forall (fun s↦by
      unfold MassHessian.response
      apply div_nonneg _ (partition_pos N).le
      apply integral_nonneg
      intro x;unfold MassAction.insert
      exact sum_nonneg (fun i _↦sum_nonneg (fun j _↦(MassKernel.bounds _).1)))
  · exact Eventually.of_forall (fun s↦(MassPerturbation.band N s).2.1)

theorem relative_weak{N:ℕ}(a:Fin N):
    Tendsto (fun s:ℝ↦deriv (deriv (fun m↦log (Z a s m/MassHessian.Z N s m))) 0)
      (𝓝 0) (𝓝 (C a)):=by
  have T:=(measured_weak a).sub (ordinary_weak_abs N)
  simp only [sub_zero] at T
  apply T.congr'
  filter_upwards [Icc_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with s H
  exact (relative_log_hessian a (abs_le.mpr H)).symm

#print axioms neutral_pair
#print axioms relative_log_hessian
#print axioms relative_weak
end AdS5CFT4.Localization.MagneticMassMeasure
