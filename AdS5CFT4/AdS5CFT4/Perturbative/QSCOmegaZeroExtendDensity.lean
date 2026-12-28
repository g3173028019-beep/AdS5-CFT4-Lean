import AdS5CFT4.Perturbative.QSCOmegaJointResidualLimit

/-! Coalesced physical branch endpoints vanish. The original
cut density can therefore be zero-extended without losing
its global half-Hölder modulus. This lets every physical
endpoint be treated as an interior point of an enlarged
integration interval when taking full bank limits. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def omegaZeroExtend(a b:ℝ)(F:ℝ→Mat4):ℝ→Mat4:=(Icc a b).indicator F

theorem omega_zero_extend_one_side(a b:ℝ)(F:ℝ→Mat4)(Za:F a=0)(Zb:F b=0)
    (M:ℝ)(M0:0≤M)(H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|)
    (x y:ℝ)(X:x∈Icc a b)(Y:y∉Icc a b):
    ‖F x‖≤M*Real.sqrt |x-y|:=by
  have D:a≤b:=X.1.trans X.2
  have L:y<a∨b<y:=by simpa only [mem_Icc,not_and_or,not_le] using Y
  rcases L with L|R
  · have B:=H a ⟨le_rfl,D⟩ x X
    rw [Za,sub_zero,abs_of_nonneg (sub_nonneg.mpr X.1)] at B
    exact B.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      rw [abs_of_nonneg (by linarith [X.1] :0≤x-y)];linarith [X.1,X.2])) M0)
  · have B:=H b ⟨D,le_rfl⟩ x X
    rw [Zb,sub_zero,abs_of_nonpos (sub_nonpos.mpr X.2)] at B
    exact B.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      rw [abs_of_nonpos (by linarith [X.2] :x-y≤0)];linarith [X.1,X.2])) M0)

theorem omega_zero_extend_holder(a b:ℝ)(F:ℝ→Mat4)(Za:F a=0)(Zb:F b=0)
    (M:ℝ)(M0:0≤M)(H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    ∀x y:ℝ,‖omegaZeroExtend a b F y-omegaZeroExtend a b F x‖≤M*Real.sqrt |y-x|:=by
  intro x y
  by_cases X:x∈Icc a b <;>by_cases Y:y∈Icc a b
  · simpa [omegaZeroExtend,indicator_of_mem X,indicator_of_mem Y] using H x X y Y
  · rw [omegaZeroExtend,indicator_of_mem X,indicator_of_notMem Y,zero_sub,norm_neg,abs_sub_comm]
    exact omega_zero_extend_one_side a b F Za Zb M M0 H x y X Y
  · rw [omegaZeroExtend,indicator_of_notMem X,indicator_of_mem Y,sub_zero]
    exact omega_zero_extend_one_side a b F Za Zb M M0 H y x Y X
  · rw [omegaZeroExtend,indicator_of_notMem X,indicator_of_notMem Y,sub_self,norm_zero]
    positivity

theorem half_holder_cont(F:ℝ→Mat4)(M:ℝ)(M0:0≤M)
    (H:∀x y:ℝ,‖F y-F x‖≤M*Real.sqrt |y-x|):Continuous F:=by
  rw [Metric.continuous_iff]
  intro x ε E
  let δ:ℝ:=(ε/(M+1))^2
  have P:0<ε/(M+1):=div_pos E (by linarith)
  refine ⟨δ,sq_pos_of_pos P,?_⟩
  intro y Y
  rw [dist_eq_norm,Real.norm_eq_abs] at Y
  rw [dist_eq_norm]
  have D:Real.sqrt |y-x|<ε/(M+1):=by
    have Z:|y-x|<δ:=Y
    simpa only [δ,Real.sqrt_sq P.le] using Real.sqrt_lt_sqrt (abs_nonneg (y-x)) Z
  apply (H x y).trans_lt
  have J:M*Real.sqrt |y-x|≤(M+1)*Real.sqrt |y-x|:=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have K:Real.sqrt |y-x| * (M+1)<ε:=(lt_div_iff₀ (by linarith :0<M+1)).mp D
  exact J.trans_lt (by simpa only [mul_comm] using K)

theorem omega_zero_extend_cont(a b:ℝ)(F:ℝ→Mat4)(Za:F a=0)(Zb:F b=0)
    (M:ℝ)(M0:0≤M)(H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    Continuous (omegaZeroExtend a b F):=
  half_holder_cont _ M M0 (omega_zero_extend_holder a b F Za Zb M M0 H)

theorem omega_extend_cauchy_same(a b A B:ℝ)(K:Icc a b⊆Icc A B)(F:ℝ→Mat4)(z:ℂ):
    omegaCauchy A B (omegaZeroExtend a b F) z=omegaCauchy a b F z:=by
  unfold omegaCauchy omegaCauchyAtom omegaZeroExtend cutMeasure
  have E:(fun y:ℝ=>(z-(y:ℂ))⁻¹ • (Icc a b).indicator F y)=
      (Icc a b).indicator (fun y:ℝ=>(z-(y:ℂ))⁻¹ • F y):=by
    funext y
    by_cases Y:y∈Icc a b
    · rw [indicator_of_mem Y,indicator_of_mem Y]
    · rw [indicator_of_notMem Y,indicator_of_notMem Y,smul_zero]
  rw [E,integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr K]

#print axioms omega_zero_extend_holder
#print axioms omega_zero_extend_cont
#print axioms omega_extend_cauchy_same
end AdS5CFT4.Perturbative.QSC.MixedQ
