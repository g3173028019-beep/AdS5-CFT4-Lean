import AdS5CFT4.Moduli.D3EllipsoidBallUVLimit
/-! Independent cutoff removal followed by the actual small-ball
variance coefficient of the selected same-anchor hemisphere trial.
This is an area comparison, not a nonlinear minimum/relative entropy
equality or a theorem about arbitrary asymptotically AdS states. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set Filter MeasureTheory
open scoped Topology Interval

theorem actual_scaled_kernel_integral {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0):
    Tendsto (fun R=>∫ t in (0:ℝ)..1,UVKernel L a R t) (𝓝[>]0)
      (𝓝 (-axisVariance a/(10*L^8))):=by
  let c:ℝ:= -axisVariance a/L^8
  let f:=fun t=>unitWeight t*c/2
  have D:=tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (l:=𝓝[>] (0:ℝ)) (F:=fun R t=>UVKernel L a R t) (f:=f)
    (fun _=>|axisVariance a/L^8|+1)
    (by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with R Rp
      exact ((kernel_t_cont Lp an az Rp).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      filter_upwards [kernel_uniform_bound Lp an az] with R hR
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      exact hR t ht)
    (integrable_const _) (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
      exact kernel_R_limit Lp an az ht.1)
  have Q:(∫ t, f t ∂(volume.restrict (Ioc (0:ℝ) 1)))= -axisVariance a/(10*L^8):=by
    rw [←intervalIntegral.integral_of_le zero_le_one]
    dsimp [f]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_mul_const,unit_weight_integral]
    unfold c
    ring
  rw [Q] at D
  simpa only [intervalIntegral.integral_of_le zero_le_one] using D

def vacSubTrial (L R:ℝ)(a:R6):ℝ:=
    (4*Real.pi*L^3*R^4)*(∫t in (0:ℝ)..1,UVKernel L a R t)

theorem actual_remove_cutoff {L R:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(Rp:0<R):
    Tendsto (fun ε=>wallBallTrial L R ε a-vacBallTrial L R ε) (𝓝[>]0)
      (𝓝 (vacSubTrial L R a)):=by
  have ci:IntegrableOn (UVKernel L a R) (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one]
    exact (kernel_t_cont Lp an az Rp).integrableOn_Icc
  have C:=intervalIntegral.continuousOn_primitive_interval_left ci
  have h0:0∈uIcc (0:ℝ) 1:=left_mem_uIcc
  have T:ContinuousWithinAt (fun e=>∫t in e..1,UVKernel L a R t) (Icc (0:ℝ) 1) 0:=by
    simpa [uIcc_of_le zero_le_one] using C 0 h0
  have O:=T.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] 0 from by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with t ht
    exact ⟨ht.1.le,ht.2.le⟩)
  have M:Tendsto (fun ε:ℝ=>ε/R) (𝓝[>]0) (𝓝[>]0):=by
    simpa [div_eq_mul_inv,mul_comm] using posScaleLimit (inv_pos.2 Rp)
  have Q:=(O.comp M).const_mul (4*Real.pi*L^3*R^4)
  apply Q.congr'
  filter_upwards [Ioo_mem_nhdsGT Rp] with ε he
  exact (scaled_cutoff_difference Lp an az he.1 he.2).symm

theorem actual_small_ball_coefficient {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0):
    Tendsto (fun R=>vacSubTrial L R a/R^4) (𝓝[>]0)
      (𝓝 (-2*Real.pi*L^3*axisVariance a/(5*L^8))):=by
  have T:=(actual_scaled_kernel_integral Lp an az).const_mul (4*Real.pi*L^3)
  have Z:4*Real.pi*L^3*(-axisVariance a/(10*L^8))= -2*Real.pi*L^3*axisVariance a/(5*L^8):=by ring
  rw [Z] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with R Rp
  unfold vacSubTrial
  field_simp [(show (0:ℝ)<R from Rp).ne']

#print axioms actual_scaled_kernel_integral
#print axioms actual_remove_cutoff
#print axioms actual_small_ball_coefficient
end AdS5CFT4.Moduli.Ellipsoid
