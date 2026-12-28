import AdS5CFT4.Perturbative.QSCOmegaJointConstantKernel

/-! Actual joint bank constant limit from real FTC primitives. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

private theorem joint_positive_ratio(b x:ℝ)(X:x<b):
    Tendsto (fun p:ℝ×ℝ=>(b-p.1)/p.2) (𝓝[upperParam] (x,0)) atTop:=by
  have L:Tendsto (fun p:ℝ×ℝ=>b-p.1) (𝓝[upperParam] (x,0)) (𝓝 (b-x)):=by
    exact ((continuous_const.sub continuous_fst).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have U:Tendsto (fun t:ℝ=>t⁻¹) (𝓝[>] 0) atTop:=tendsto_inv_nhdsGT_zero
  have I:Tendsto (fun p:ℝ×ℝ=>p.2⁻¹) (𝓝[upperParam] (x,0)) atTop:=U.comp (upperParam_snd_tendsto x)
  have P:Tendsto (fun p:ℝ×ℝ=>(b-p.1)*p.2⁻¹) (𝓝[upperParam] (x,0)) atTop:=
    Filter.Tendsto.pos_mul_atTop (sub_pos.mpr X) L I
  exact P.congr' (Eventually.of_forall (fun p=>by dsimp only;rw [div_eq_mul_inv]))

private theorem joint_negative_ratio(a x:ℝ)(X:a<x):
    Tendsto (fun p:ℝ×ℝ=>(a-p.1)/p.2) (𝓝[upperParam] (x,0)) atBot:=by
  have L:Tendsto (fun p:ℝ×ℝ=>a-p.1) (𝓝[upperParam] (x,0)) (𝓝 (a-x)):=by
    exact ((continuous_const.sub continuous_fst).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have U:Tendsto (fun t:ℝ=>t⁻¹) (𝓝[>] 0) atTop:=tendsto_inv_nhdsGT_zero
  have I:Tendsto (fun p:ℝ×ℝ=>p.2⁻¹) (𝓝[upperParam] (x,0)) atTop:=U.comp (upperParam_snd_tendsto x)
  have P:Tendsto (fun p:ℝ×ℝ=>(a-p.1)*p.2⁻¹) (𝓝[upperParam] (x,0)) atBot:=
    Filter.Tendsto.neg_mul_atTop (sub_neg.mpr X) L I
  exact P.congr' (Eventually.of_forall (fun p=>by dsimp only;rw [div_eq_mul_inv]))

theorem joint_poisson_const_limit(a b x:ℝ)(X:x∈Ioo a b):
    Tendsto (fun p:ℝ×ℝ=>Real.arctan ((b-p.1)/p.2)-Real.arctan ((a-p.1)/p.2))
      (𝓝[upperParam] (x,0)) (𝓝 Real.pi):=by
  have A:Tendsto Real.arctan atTop (𝓝 (Real.pi/2)):=Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have B:Tendsto Real.arctan atBot (𝓝 (-(Real.pi/2))):=Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have L:Tendsto (fun p:ℝ×ℝ=>Real.arctan ((b-p.1)/p.2)) (𝓝[upperParam] (x,0)) (𝓝 (Real.pi/2)):=
    A.comp (joint_positive_ratio b x X.2)
  have R:Tendsto (fun p:ℝ×ℝ=>Real.arctan ((a-p.1)/p.2)) (𝓝[upperParam] (x,0)) (𝓝 (-(Real.pi/2))):=
    B.comp (joint_negative_ratio a x X.1)
  rw [show Real.pi=Real.pi/2-(-(Real.pi/2)) by ring]
  exact L.sub R

theorem joint_cauchy_const_upper(a b x:ℝ)(X:x∈Ioo a b):
    Tendsto (fun p:ℝ×ℝ=>scalarCauchyConst a b p.1 p.2) (𝓝[upperParam] (x,0))
      (𝓝 ((Omega.PVlog a b x:ℂ)-I*Real.pi)):=by
  have L:ContinuousAt (fun p:ℝ×ℝ=>Real.log ((p.1-a)^2+p.2^2)) (x,0):=
    (by fun_prop:ContinuousAt (fun p:ℝ×ℝ=>(p.1-a)^2+p.2^2) (x,0)).log
      (by simp;exact sub_ne_zero.mpr X.1.ne')
  have R:ContinuousAt (fun p:ℝ×ℝ=>Real.log ((p.1-b)^2+p.2^2)) (x,0):=
    (by fun_prop:ContinuousAt (fun p:ℝ×ℝ=>(p.1-b)^2+p.2^2) (x,0)).log
      (by simp;exact sub_ne_zero.mpr X.2.ne)
  have H:Tendsto (fun p:ℝ×ℝ=>(Real.log ((p.1-a)^2+p.2^2)-Real.log ((p.1-b)^2+p.2^2))/2)
      (𝓝[upperParam] (x,0)) (𝓝 (Omega.PVlog a b x)):=by
    simpa [Omega.PVlog] using ((L.tendsto.sub R.tendsto).div_const 2).mono_left nhdsWithin_le_nhds
  have J:=H.ofReal.sub ((joint_poisson_const_limit a b x X).ofReal.const_mul I)
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with p P
  exact (scalar_cauchy_const_exact a b p.1 p.2 (X.1.le.trans X.2.le) P).symm

#print axioms joint_poisson_const_limit
#print axioms joint_cauchy_const_upper
end AdS5CFT4.Perturbative.QSC.MixedQ
