import AdS5CFT4.Perturbative.QSCOmegaHolderDiagonal

/-! For the literal matrix cut density with square-root Hölder modulus,
the true subtracted principal-value atom is L1 and its paired quadratic
division is also absolutely integrable on the whole measured cut square.
A global Lipschitz bound (false at generic branch endpoints) is not needed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_sub_holder_bound(F:ℝ→Mat4)(x y M:ℝ)(M0:0≤M)
    (H:‖F y-F x‖≤M*Real.sqrt |y-x|):
    ‖omegaSubPV F x y‖≤M*omegaHalfSing (y-x):=by
  by_cases E:x=y
  · subst y
    simp [omegaSubPV,omegaHalfSing]
  · have D:0 < |y-x| :=abs_pos.mpr (sub_ne_zero.mpr (Ne.symm E))
    have T:0 < Real.sqrt |y-x| :=Real.sqrt_pos.mpr D
    unfold omegaSubPV omegaHalfSing
    rw [norm_smul,norm_inv,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm x y]
    calc
      _≤|y-x|⁻¹*(M*Real.sqrt |y-x|):=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr D.le)
      _=M*(Real.sqrt |y-x|)⁻¹:=by
        field_simp [T.ne',D.ne']
        nlinarith [Real.sq_sqrt D.le]

theorem omega_sub_holder_fiber(a b:ℝ)(F:ℝ→Mat4)(C:ContinuousOn F (Icc a b))
    (x M:ℝ)(X:x∈Icc a b)(M0:0≤M)
    (H:∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    Integrable (omegaSubPV F x) (cutMeasure a b):=by
  apply ((omega_half_fiber a b x (X.1.trans X.2)).const_mul M).mono'
  · unfold omegaSubPV
    have A:AEStronglyMeasurable (fun y:ℝ=>((x:ℂ)-(y:ℂ))⁻¹) (cutMeasure a b):=
      (measurable_const.sub Complex.continuous_ofReal.measurable).inv.aestronglyMeasurable
    have B:AEStronglyMeasurable (fun y:ℝ=>F y-F x) (cutMeasure a b):=
      (C.sub continuous_const.continuousOn).aestronglyMeasurable measurableSet_Icc
    exact A.smul B
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
    exact omega_sub_holder_bound F x y M M0 (H y Y)

theorem omega_pol_norm(W F:Mat4):‖omegaPol W F‖≤6*‖W‖*‖F‖:=by
  have K(i j k l:Fin 4):‖W i j*F k l‖≤‖W‖*‖F‖:=by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm W) (Matrix.norm_apply_le_norm F)
      (norm_nonneg _) (norm_nonneg _)
  have L(i j k l:Fin 4):‖F i j*W k l‖≤‖W‖*‖F‖:=by rw [mul_comm];exact K _ _ _ _
  unfold omegaPol
  calc
    _ ≤ ‖W 0 1*F 2 3+F 0 1*W 2 3-W 0 2*F 1 3-F 0 2*W 1 3+W 0 3*F 1 2‖+
        ‖F 0 3*W 1 2‖:=norm_add_le _ _
    _ ≤ (‖W 0 1*F 2 3+F 0 1*W 2 3-W 0 2*F 1 3-F 0 2*W 1 3‖+‖W 0 3*F 1 2‖)+
        ‖F 0 3*W 1 2‖:=by gcongr;exact norm_add_le _ _
    _ ≤ ((‖W 0 1*F 2 3+F 0 1*W 2 3-W 0 2*F 1 3‖+‖F 0 2*W 1 3‖)+‖W 0 3*F 1 2‖)+
        ‖F 0 3*W 1 2‖:=by gcongr;exact norm_sub_le _ _
    _ ≤ (((‖W 0 1*F 2 3+F 0 1*W 2 3‖+‖W 0 2*F 1 3‖)+‖F 0 2*W 1 3‖)+‖W 0 3*F 1 2‖)+
        ‖F 0 3*W 1 2‖:=by gcongr;exact norm_sub_le _ _
    _ ≤ ((((‖W 0 1*F 2 3‖+‖F 0 1*W 2 3‖)+‖W 0 2*F 1 3‖)+‖F 0 2*W 1 3‖)+‖W 0 3*F 1 2‖)+
        ‖F 0 3*W 1 2‖:=by gcongr;exact norm_add_le _ _
    _ ≤ 6*‖W‖*‖F‖:=by
      linarith [K 0 1 2 3,L 0 1 2 3,K 0 2 1 3,L 0 2 1 3,K 0 3 1 2,L 0 3 1 2]

theorem omega_divpol_holder_integrable(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)
    (C:ContinuousOn F (Icc a b))(P:∀x∈Icc a b,omegaPf (F x)=0)
    (M:ℝ)(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    Integrable (omegaDivPol F) ((cutMeasure a b).prod (cutMeasure a b)):=by
  obtain ⟨K,B⟩:=isCompact_Icc.exists_bound_of_continuousOn C
  have K0:0≤K:=(norm_nonneg (F a)).trans (B a ⟨le_rfl,A⟩)
  apply ((omega_half_double a b A).const_mul (6*K*M)).mono'
  · have E:AEStronglyMeasurable F (cutMeasure a b):=C.aestronglyMeasurable measurableSet_Icc
    unfold omegaDivPol
    simp_rw [div_eq_mul_inv]
    exact (omega_pol_cont.comp_aestronglyMeasurable (E.comp_fst.prodMk E.comp_snd)).mul
      (((Complex.continuous_ofReal.measurable.comp measurable_fst).sub
      (Complex.continuous_ofReal.measurable.comp measurable_snd)).inv.aestronglyMeasurable)
  · filter_upwards [ae_cut_pair a b] with ⟨x,y⟩ X
    change ‖omegaDivPol F (x,y)‖≤6*K*M*omegaHalfSing (y-x)
    rw [←omega_pol_pv_atom F x y (P x X.1)]
    calc
      _≤6*‖F x‖*‖omegaSubPV F x y‖:=omega_pol_norm _ _
      _≤6*K*(M*omegaHalfSing (y-x)):=by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (B x X.1) (by norm_num))
          (omega_sub_holder_bound F x y M M0 (H x X.1 y X.2)) (norm_nonneg _) (by positivity)
      _=6*K*M*omegaHalfSing (y-x):=by ring

#print axioms omega_sub_holder_fiber
#print axioms omega_divpol_holder_integrable
end AdS5CFT4.Perturbative.QSC.MixedQ
