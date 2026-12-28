import AdS5CFT4.Localization.WilsonIntegratedStrongPrimitive
/-! Actual finite endpoint limits, including cancellation of
the logarithm at r→1. We use log derivative at zero and one,
r log r→0, and elementary two-sided log inequalities, not an
unverified power expansion. At r→1, |1+F|≤(1−r)/r suppresses
the divergent angular logarithm. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonIntegratedStrong
lemma rlog_zero : Tendsto (fun r:ℝ↦r*log r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa only [rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
lemma log_ratio_one : Tendsto (fun r:ℝ↦log r/(r-1)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have H:=((hasDerivAt_log (one_ne_zero : (1:ℝ)≠0)).tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1:ℝ)))
  rw [inv_one] at H
  apply H.congr'
  filter_upwards with r
  rw [slope_def_field,log_one,sub_zero]
lemma angle_ratio_zero : Tendsto (fun r:ℝ↦angleLog r/r) (𝓝[>] (0:ℝ)) (𝓝 2):=by
  have A:=((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num)
  have B:=((hasDerivAt_id (0:ℝ)).const_sub 1).log (by norm_num)
  have D:HasDerivAt angleLog 2 0:=by convert A.sub B using 1 <;> first | rfl | norm_num
  simpa only [angleLog,zero_add,add_zero,sub_zero,log_one,inv_mul_eq_div,smul_eq_mul] using
    D.tendsto_slope_zero_right
lemma rF_zero : Tendsto (fun r:ℝ↦r*(1+F r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have R:Tendsto (fun r:ℝ↦r) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have B: Tendsto (fun r:ℝ↦(1+r^2)/(1-r^2)) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    convert (((R.pow 2).const_add 1).div ((R.pow 2).const_sub 1) (by norm_num)) using 1 <;> first | rfl | norm_num
  have C:=R.add (rlog_zero.mul B)
  simp only [zero_mul,add_zero] at C
  apply C.congr'
  filter_upwards with r
  unfold F
  ring
lemma T_zero : Tendsto tailPrim (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have R:Tendsto (fun r:ℝ↦r) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have A: Tendsto (fun r:ℝ↦1-r^2) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa using (R.pow 2).const_sub 1
  have B:=(rlog_zero.const_mul 2).div A one_ne_zero
  simp only [mul_zero,zero_div] at B
  apply B.congr'
  filter_upwards with r
  unfold tailPrim
  simp only [Pi.div_apply]
  ring
theorem prim_zero : Tendsto prim (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:=(rF_zero.mul angle_ratio_zero).sub T_zero
  simp only [zero_mul,sub_zero] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with r R
  change 0<r at R
  unfold prim
  field_simp [R.ne']
  <;>ring
lemma F_bound{r:ℝ}(R:r∈Ioo (0:ℝ) 1):|1+F r|≤(1-r)/r:=by
  let K:ℝ:=(1+r^2)/(1-r^2)
  have P:0<K:=div_pos (by positivity) (omSq_pos R)
  have D:1+r≠0:=by linarith [R.1]
  have E:1-r≠0:=sub_ne_zero.mpr R.2.ne'
  have S:1-r^2=(1-r)*(1+r):=by ring
  have lo:=mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos R.1) P.le
  have hi:=mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos R.1) P.le
  have L:1+(1-r⁻¹)*K=-(1-r)/(r*(1+r)):=by
    unfold K
    rw [S]
    field_simp [D,E,R.1.ne']
    <;>ring
  have H:1+(r-1)*K=r*(1-r)/(1+r):=by
    unfold K
    rw [S]
    field_simp [D,E]
    <;>ring
  have eqF:F r=log r*K:=by unfold F K;ring
  rw [eqF,abs_le]
  constructor
  · calc
      -((1-r)/r) ≤ -(1-r)/(r*(1+r)) := by
        have A0:0≤(1-r)/r:=div_nonneg (sub_nonneg.mpr R.2.le) R.1.le
        rw [neg_div,←div_div]
        exact neg_le_neg (div_le_self A0 (by linarith [R.1]))
      _ = 1+(1-r⁻¹)*K := L.symm
      _ ≤ 1+log r*K := by linarith
  · calc
      1+log r*K ≤ 1+(r-1)*K := by linarith
      _ = r*(1-r)/(1+r) := H
      _ ≤ (1-r)/r := by
        have B:0≤1-r:=sub_nonneg.mpr R.2.le
        apply (div_le_div_iff₀ (by linarith [R.1] : 0<1+r) R.1).mpr
        have S2:r^2≤1:=by simpa using pow_le_pow_left₀ R.1.le R.2.le 2
        nlinarith [mul_nonneg B (sub_nonneg.mpr S2),mul_nonneg B R.1.le]
lemma oneSubLog_one : Tendsto (fun r:ℝ↦(1-r)*angleLog r) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have R:Tendsto (fun r:ℝ↦r) (𝓝[<] (1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
  have S:Tendsto (fun r:ℝ↦1-r) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa using R.const_sub 1
  have S':Tendsto (fun r:ℝ↦1-r) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨S,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r Rr
    change r<1 at Rr
    exact sub_pos.mpr Rr
  have A:=((R.const_add 1).log (by norm_num : (1+1:ℝ)≠0))
  have B:=(S.mul A).sub (rlog_zero.comp S')
  simp only [zero_mul,sub_zero] at B
  apply B.congr'
  filter_upwards with r
  unfold angleLog
  simp only [Function.comp_apply]
  ring
lemma F_angle_one : Tendsto (fun r:ℝ↦(1+F r)*angleLog r) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have R:Tendsto (fun r:ℝ↦r) (𝓝[<] (1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
  have B:=oneSubLog_one.div R one_ne_zero
  simp only [zero_div] at B
  apply squeeze_zero_norm' _ B
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r R1 R0
  have Q:r∈Ioo (0:ℝ) 1:=⟨R0,R1⟩
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (angleLog_nonneg Q)]
  calc _≤((1-r)/r)*angleLog r:=mul_le_mul_of_nonneg_right (F_bound Q) (angleLog_nonneg Q)
       _=_:=by change (1-r)/r*angleLog r=(1-r)*angleLog r/r;ring
lemma T_one : Tendsto tailPrim (𝓝[<] (1:ℝ)) (𝓝 (-1)):=by
  have R:Tendsto (fun r:ℝ↦r) (𝓝[<] (1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
  have A: Tendsto (fun r:ℝ↦2*r/(1+r)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    convert ((R.const_mul 2).div (R.const_add 1) (by norm_num)) using 1 <;> first | rfl | norm_num
  have B:=(A.mul log_ratio_one).neg
  simp only [one_mul] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r R1 R0
  change r<1 at R1
  unfold tailPrim
  have D:1+r≠0:=by linarith
  have E:1-r≠0:=sub_ne_zero.mpr R1.ne'
  rw [show 1-r^2=(1-r)*(1+r) by ring]
  field_simp [D,E,sub_ne_zero.mpr R1.ne]
  <;>ring
theorem prim_one : Tendsto prim (𝓝[<] (1:ℝ)) (𝓝 1):=by
  change Tendsto (fun r:ℝ↦(1+F r)*angleLog r-tailPrim r) (𝓝[<] 1) (𝓝 1)
  simpa only [zero_sub,neg_neg] using F_angle_one.sub T_one
#print axioms prim_zero
#print axioms prim_one
end AdS5CFT4.Localization.WilsonIntegratedStrong
