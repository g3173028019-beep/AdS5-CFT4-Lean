import AdS5CFT4.Perturbative.QSCOmegaHolderResidual

/-! Actual half-sum convergence at an interior cut point with only
square-root Hölder modulus. The original finite-cut logarithm remains;
dominated convergence uses the true locally integrable half singularity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_holder_reg_bound(f:ℝ→ℂ)(x y M e:ℝ)(M0:0≤M)(E:0<e)
    (H:‖f y-f x‖≤M*Real.sqrt |y-x|):
    ‖(f y-f x)*(Omega.regKernel e x y:ℂ)‖≤M*omegaHalfSing (y-x):=by
  by_cases Y:x=y
  · subst y
    simp [omegaHalfSing]
  · have N:0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm Y))
    have T:0 < Real.sqrt |y-x| := Real.sqrt_pos.mpr N
    have D:0<(x-y)^2+e^2:=by positivity
    have K:|Omega.regKernel e x y|≤|y-x|⁻¹:=by
      unfold Omega.regKernel
      rw [abs_div,abs_of_pos D,abs_sub_comm x y]
      apply (div_le_iff₀ D).2
      rw [←div_eq_inv_mul,le_div_iff₀ N,abs_mul_abs_self]
      nlinarith [sq_nonneg e]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _≤(M*Real.sqrt |y-x|)*|y-x|⁻¹:=
        mul_le_mul H K (abs_nonneg _) (by positivity)
      _=M*omegaHalfSing (y-x):=by
        unfold omegaHalfSing
        field_simp [N.ne',T.ne']
        nlinarith [Real.sq_sqrt N.le]

theorem omega_holder_residual_limit(a b x M:ℝ)(X:x∈Icc a b)(f:ℝ→ℂ)
    (F:ContinuousOn f (Icc a b))(M0:0≤M)
    (H:∀y∈Icc a b,‖f y-f x‖≤M*Real.sqrt |y-x|):
    Tendsto (fun e:ℝ=>∫y in Icc a b,(f y-f x)*(Omega.regKernel e x y:ℂ))
      (𝓝[>] 0) (𝓝 (∫y in Icc a b,(f y-f x)/((x:ℂ)-(y:ℂ)))):=by
  apply tendsto_integral_filter_of_dominated_convergence (μ:=cutMeasure a b)
    (fun y=>M*omegaHalfSing (y-x))
  · filter_upwards [self_mem_nhdsWithin] with e E
    have C:Continuous (fun y:ℝ=>(Omega.regKernel e x y:ℂ)):=
      Complex.continuous_ofReal.comp (Omega.regKernel_cont e x E)
    exact ((F.sub continuous_const.continuousOn).mul C.continuousOn).integrableOn_Icc.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e E
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
    exact omega_holder_reg_bound f x y M e M0 E (H y Y)
  · exact (omega_half_fiber a b x (X.1.trans X.2)).const_mul M
  · filter_upwards with y
    exact Omega.pv_pointwise f x y

theorem omega_holder_pv_limit(a b x M:ℝ)(X:x∈Ioo a b)(f:ℝ→ℂ)
    (F:ContinuousOn f (Icc a b))(M0:0≤M)
    (H:∀y∈Icc a b,‖f y-f x‖≤M*Real.sqrt |y-x|):
    Tendsto (fun e:ℝ=>∫y in Icc a b,f y*(Omega.regKernel e x y:ℂ))
      (𝓝[>] 0) (𝓝 (Omega.PVvalue a b x f)):=by
  have A:=omega_holder_residual_limit a b x M (Ioo_subset_Icc_self X) f F M0 H
  have B:=(Omega.regKernel_limit a b x X).ofReal.const_mul (f x)
  have J:=A.add B
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have C:Continuous (fun y:ℝ=>(Omega.regKernel e x y:ℂ)):=
    Complex.continuous_ofReal.comp (Omega.regKernel_cont e x E)
  have D:IntegrableOn (fun y:ℝ=>(f y-f x)*(Omega.regKernel e x y:ℂ)) (Icc a b):=
    ((F.sub continuous_const.continuousOn).mul C.continuousOn).integrableOn_Icc
  have K:IntegrableOn (fun y:ℝ=>f x*(Omega.regKernel e x y:ℂ)) (Icc a b):=
    (continuous_const.mul C).continuousOn.integrableOn_Icc
  rw [←integral_complex_ofReal,←MeasureTheory.integral_const_mul,←integral_add D K]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  dsimp only
  ring

theorem omega_holder_actual_mean(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (Omega.rapiditySegment g))
    (x M:ℝ)(X:x∈Ioo (-2*g) (2*g))(M0:0≤M)
    (L:∀y∈Omega.cutSegment g,‖Omega.densityInExp f y-Omega.densityInExp f (Omega.expReal x)‖≤
      M*Real.sqrt |y-Omega.expReal x|):
    Tendsto (fun e:ℝ=>(Omega.rawOmega g f (Omega.lowerBank x e)+Omega.rawOmega g f (Omega.upperBank x e))/2)
      (𝓝[>] 0) (𝓝 (Omega.omegaPV g f x)):=by
  have A:Omega.expReal x∈Ioo (Omega.cutLo g) (Omega.cutHi g):=
    ⟨Omega.expReal_strictMono X.1,Omega.expReal_strictMono X.2⟩
  have H:=(omega_holder_pv_limit (Omega.cutLo g) (Omega.cutHi g) (Omega.expReal x) M A
    (Omega.densityInExp f) (Omega.expDensity_continuous g G f F) M0 L).const_mul (I/(2*Real.pi))
  have K:=H.const_add (Omega.sourceMoment g f)
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with e E
  have Z:Omega.OffCut g (Omega.expCoord (Omega.upperBank x e)):=by
    rw [Omega.expCoord_upper x e E];exact Omega.offCut_upper _ _ _ E
  have Y:Omega.OffCut g (Omega.expCoord (Omega.lowerBank x e)):=by
    rw [Omega.expCoord_lower x e E];exact Omega.offCut_lower _ _ _ E
  rw [Omega.actual_omega_cauchy g G f F _ Z,Omega.actual_omega_cauchy g G f F _ Y,
    Omega.expCoord_upper x e E,Omega.expCoord_lower x e E]
  -- The actual Cauchy coordinate here is the exponentiated rapidity.
  have J':=Omega.cauchy_mean_actual g G f F (Omega.expReal x) e E
  unfold Omega.cutSegment at J'
  linear_combination -(I/(2*(Real.pi:ℂ)))*J'

#print axioms omega_holder_actual_mean
end AdS5CFT4.Perturbative.QSC.MixedQ
