import AdS5CFT4.Perturbative.QSCOmegaJointBankLower
import AdS5CFT4.Perturbative.QSCOmegaZeroExtendDensity

/-! The true unrestricted bank limits also exist at the two
physical branch endpoints: zero-extend the measured density beyond
them to a larger interval, preserving the actual Cauchy integral
exactly and making those endpoints interior points of the
auxiliary integration interval. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem joint_cut_bank_limit_exists(a b x M:ℝ)(F:ℝ→Mat4)(X:x∈Icc a b)
    (Za:F a=0)(Zb:F b=0)(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    ∃U V:Mat4,
      Tendsto (fun p:ℝ×ℝ=>omegaCauchy a b F ((p.1:ℂ)+I*(p.2:ℂ))) (𝓝[upperParam] (x,0)) (𝓝 U)∧
      Tendsto (fun p:ℝ×ℝ=>omegaCauchy a b F ((p.1:ℂ)+I*(p.2:ℂ))) (𝓝[lowerParam] (x,0)) (𝓝 V):=by
  let F0:=omegaZeroExtend a b F
  have C0:Continuous F0:=omega_zero_extend_cont a b F Za Zb M M0 H
  have H0:=omega_zero_extend_holder a b F Za Zb M M0 H
  have X0:x∈Ioo (a-1) (b+1):=⟨by linarith [X.1],by linarith [X.2]⟩
  have K:Icc a b⊆Icc (a-1) (b+1):=fun y Y=>⟨by linarith [Y.1],by linarith [Y.2]⟩
  have U:=omega_joint_cauchy_upper (a-1) (b+1) x M F0 X0 C0.continuousOn M0
    (fun u _ v _=>H0 u v)
  have V:=omega_joint_cauchy_lower (a-1) (b+1) x M F0 X0 C0.continuousOn M0
    (fun u _ v _=>H0 u v)
  refine ⟨_,_,U.congr' (Eventually.of_forall (fun p=>omega_extend_cauchy_same a b (a-1) (b+1) K F _)),
    V.congr' (Eventually.of_forall (fun p=>omega_extend_cauchy_same a b (a-1) (b+1) K F _))⟩

theorem upper_vertical_param(x:ℝ):
    Tendsto (fun e:ℝ=>(x,e)) (𝓝[>] 0) (𝓝[upperParam] (x,0)):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
  · exact ((continuous_const.prodMk continuous_id).continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · exact self_mem_nhdsWithin

theorem lower_vertical_param(x:ℝ):
    Tendsto (fun e:ℝ=>(x,-e)) (𝓝[>] 0) (𝓝[lowerParam] (x,0)):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
  · have L:Continuous (fun e:ℝ=>(x,-e)):=by fun_prop
    simpa using L.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with e E
    change -e<0;exact neg_lt_zero.mpr E

#print axioms joint_cut_bank_limit_exists
end AdS5CFT4.Perturbative.QSC.MixedQ
