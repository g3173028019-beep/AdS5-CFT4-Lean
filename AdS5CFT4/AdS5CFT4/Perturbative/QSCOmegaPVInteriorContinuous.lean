import AdS5CFT4.Perturbative.QSCOmegaModeLeastSquares

/-! True continuity of the subtracted measured PV integral in the
interior cut. The compact-cut Hölder modulus gives L1 at each point;
local Lipschitz control away from endpoints gives a uniform
constant majorant around any interior point. Thus the nonlinear
target in the zero-mode equations is an actual continuous function,
not just an almost-everywhere equivalence class. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix MeasureTheory Set Filter Metric
open scoped Matrix.Norms.Elementwise Topology NNReal
set_option backward.isDefEq.respectTransparency false

theorem omega_sub_norm_formula(F:ℝ→Mat4)(x y:ℝ):
    ‖omegaSubPV F x y‖=|x-y|⁻¹*‖F y-F x‖:=by
  unfold omegaSubPV
  rw [norm_smul,norm_inv,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem omega_sub_local_bound(F:ℝ→Mat4)(x y K:ℝ)(K0:0≤K)
    (H:‖F y-F x‖≤K*|y-x|):‖omegaSubPV F x y‖≤K:=by
  by_cases E:x=y
  · subst y
    simp [omegaSubPV,K0]
  · rw [omega_sub_norm_formula,abs_sub_comm]
    have P:0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm E))
    calc
      _≤|y-x|⁻¹*(K*|y-x|):=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr P.le)
      _=K:=by field_simp [P.ne']

theorem omega_sub_far_bound(F:ℝ→Mat4)(x y B δ:ℝ)(B0:0≤B)(D:0<δ)
    (X:‖F x‖≤B)(Y:‖F y‖≤B)(S:δ/2≤|x-y|):
    ‖omegaSubPV F x y‖≤4*B/δ:=by
  rw [omega_sub_norm_formula]
  have H:‖F y-F x‖≤2*B:=(norm_sub_le _ _).trans (by linarith)
  have P:0 < |x-y| :=(by positivity:0<δ/2).trans_le S
  calc
    _≤(δ/2)⁻¹*(2*B):=mul_le_mul (inv_anti₀ (by positivity:0<δ/2) S) H (norm_nonneg _) (inv_nonneg.mpr (by positivity))
    _=4*B/δ:=by field_simp [D.ne'];ring

theorem omega_sub_continuousAt_x(F:ℝ→Mat4)(x y:ℝ)
    (C:ContinuousAt F x)(Y:y≠x):ContinuousAt (fun t=>omegaSubPV F t y) x:=by
  unfold omegaSubPV
  have H:ContinuousAt (fun t:ℝ=>(t:ℂ)-(y:ℂ)) x:=by fun_prop
  exact (H.inv₀ (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm Y)))).smul (continuousAt_const.sub C)

theorem omega_sub_integral_interior_cont(a b:ℝ)(F:ℝ→Mat4)
    (C:ContinuousOn F (Icc a b))(L:LocallyLipschitzOn (Ioo a b) F)
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (fun x=>∫y,omegaSubPV F x y ∂cutMeasure a b) (Ioo a b):=by
  intro x X
  apply ContinuousAt.continuousWithinAt
  obtain ⟨K,t,T,L0⟩:=L X
  have T0:t∈𝓝 x:=by rwa [isOpen_Ioo.nhdsWithin_eq X] at T
  obtain ⟨δ,D,E⟩:=Metric.mem_nhds_iff.mp (inter_mem T0 (isOpen_Ioo.mem_nhds X))
  obtain ⟨B,Bnd⟩:=isCompact_Icc.exists_bound_of_continuousOn C
  have B0:0≤B:=(norm_nonneg (F x)).trans (Bnd x (Ioo_subset_Icc_self X))
  have D2:0<δ/2:=div_pos D (by norm_num)
  have X0:∀ᶠz:ℝ in 𝓝 x,z∈ball x (δ/2):=Metric.ball_mem_nhds x D2
  have X1:∀z∈ball x (δ/2),z∈ball x δ:=fun z Z=>mem_ball.mpr
    ((mem_ball.mp Z).trans (by linarith))
  apply tendsto_integral_filter_of_dominated_convergence (μ:=cutMeasure a b) (fun _=>max (K:ℝ) (4*B/δ))
  · filter_upwards [X0] with z Z
    have U:Icc a b ⊇ Ioo a b:=Ioo_subset_Icc_self
    have V:z∈Icc a b:=U (E (X1 z Z)).2
    exact (omega_sub_holder_fiber a b F C z M V M0 (H z V)).aestronglyMeasurable
  · filter_upwards [X0] with z Z
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
    have ZX:=E (X1 z Z)
    by_cases V:y∈ball x δ
    · have P:=L0.dist_le_mul y (E V).1 z ZX.1
      have PP:‖F y-F z‖≤K*|y-z|:=by simpa only [dist_eq_norm,Real.norm_eq_abs] using P
      exact (omega_sub_local_bound F z y K K.coe_nonneg PP).trans (le_max_left _ _)
    · have F0:δ≤dist y x:=le_of_not_gt (fun h=>V (mem_ball.mpr h))
      have F1:dist z x<δ/2:=mem_ball.mp Z
      have F2:δ/2≤|z-y|:=by
        have A:=dist_triangle y z x
        rw [dist_comm y z,Real.dist_eq z y] at A
        linarith
      exact (omega_sub_far_bound F z y B δ B0 D (Bnd z (Ioo_subset_Icc_self ZX.2))
        (Bnd y Y) F2).trans (le_max_right _ _)
  · exact integrable_const _
  · filter_upwards [Measure.ae_ne (cutMeasure a b) x] with y Y
    exact (omega_sub_continuousAt_x F x y
      (C.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds X) Ioo_subset_Icc_self)) Y).tendsto

theorem omega_PVlog_interior_cont(a b:ℝ):
    ContinuousOn (fun x:ℝ=>(Omega.PVlog a b x:ℂ)) (Ioo a b):=by
  have X:ContinuousOn (fun x:ℝ=>Real.log ((x-a)^2)) (Ioo a b):=
    ((continuous_id.sub continuous_const).pow 2).continuousOn.log (fun x X=>pow_ne_zero _ (sub_ne_zero.mpr X.1.ne'))
  have Y:ContinuousOn (fun x:ℝ=>Real.log ((x-b)^2)) (Ioo a b):=
    ((continuous_id.sub continuous_const).pow 2).continuousOn.log (fun x X=>pow_ne_zero _ (sub_ne_zero.mpr X.2.ne))
  exact Complex.continuous_ofReal.comp_continuousOn ((X.sub Y).div_const _)

theorem omega_regular_interior_cont(a b:ℝ)(F:ℝ→Mat4)(W:Mat4)(c:ℂ)
    (C:ContinuousOn F (Icc a b))(L:LocallyLipschitzOn (Ioo a b) F)
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (omegaRegular a b W c F) (Ioo a b):=by
  have A:=omega_sub_integral_interior_cont a b F C L M M0 H
  have B:=omega_PVlog_interior_cont a b
  have D:ContinuousOn (fun x=>(Omega.PVlog a b x:ℂ) • F x) (Ioo a b):=
    B.smul (C.mono Ioo_subset_Icc_self)
  have E:ContinuousOn (fun x=>(∫y,omegaSubPV F x y ∂cutMeasure a b)+(Omega.PVlog a b x:ℂ) • F x)
      (Ioo a b):=A.add D
  unfold omegaRegular
  have Y:=E.const_smul c
  exact Y.const_add W


#print axioms omega_sub_integral_interior_cont
#print axioms omega_regular_interior_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
