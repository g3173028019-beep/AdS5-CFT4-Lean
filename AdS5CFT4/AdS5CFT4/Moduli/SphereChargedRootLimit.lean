import AdS5CFT4.Moduli.SphereChargedRootIdentity
/-! Endpoint of the *actual* free Haar first-winding root.
Both charged lowest Boltzmann factors and the small gapped
fugacity are controlled as |χ|→1. At χ→1⁻ the leading
gapped contribution is exactly 16, obtained from the
previous independently checked literal root equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Set Filter
open scoped Topology

theorem aRoot_limit:Tendsto aRoot (𝓝[<] (1:ℝ)) (𝓝 0):=by
  exact tendsto_exp_atBot.comp (critical_curve_Bose_limit.const_mul_atTop_of_neg (by norm_num: (-2:ℝ)<0))

theorem tRoot_ratio_eq(χ:ℝ):tRoot χ/aRoot χ=exp (-2*criticalB χ*χ):=by
  unfold tRoot aRoot tBoltz aBoltz
  rw [←exp_sub]
  congr 1;ring

theorem tRoot_ratio_limit:Tendsto (fun χ=>tRoot χ/aRoot χ) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have L:Tendsto (fun χ=>exp (-criticalB χ)) (𝓝[<] (1:ℝ)) (𝓝 0):=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp critical_curve_Bose_limit)
  apply squeeze_zero' _ _ L
  · exact Eventually.of_forall (fun χ=>by rw [tRoot_ratio_eq];exact (exp_pos _).le)
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num:(1/2:ℝ)<1)] with χ h
    have C:|χ|<1:=by rw [abs_of_pos (by linarith [h.1])];exact h.2
    have B:0<criticalB χ:=(criticalB_spec C).1
    rw [tRoot_ratio_eq]
    apply exp_le_exp.mpr
    nlinarith only [mul_nonneg B.le (show 0≤2*χ-1 by linarith [h.1])]

theorem tRoot_limit:Tendsto tRoot (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have L:=tRoot_ratio_limit.mul aRoot_limit
  simp only [mul_zero] at L
  apply L.congr'
  exact Eventually.of_forall fun χ=>div_mul_cancel₀ _ (exp_pos _).ne'

theorem sRoot_range{χ:ℝ}(h:χ∈Ioo (0:ℝ) 1):0 < sRoot χ ∧ sRoot χ<1:=by
  have C:|χ|<1:=by simpa [abs_of_pos h.1] using h.2
  have B:0<criticalB χ:=(criticalB_spec C).1
  unfold sRoot sBoltz
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr h.2))⟩
theorem aRoot_range{χ:ℝ}(h:χ∈Ioo (0:ℝ) 1):0 < aRoot χ ∧ aRoot χ<1:=by
  have C:|χ|<1:=by simpa [abs_of_pos h.1] using h.2
  have B:0<criticalB χ:=(criticalB_spec C).1
  unfold aRoot aBoltz
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
theorem tRoot_small{χ:ℝ}(h:χ∈Ioo (0:ℝ) 1):0 < tRoot χ ∧ tRoot χ ≤ aRoot χ:=by
  have C:|χ|<1:=by simpa [abs_of_pos h.1] using h.2
  have B:0<criticalB χ:=(criticalB_spec C).1
  unfold tRoot tBoltz aRoot aBoltz
  exact ⟨exp_pos _,exp_le_exp.mpr (by nlinarith only [mul_nonneg B.le h.1.le])⟩

theorem sRoot_bound{χ:ℝ}(h:χ∈Ioo (0:ℝ) 1):0≤1-sRoot χ ∧ 1-sRoot χ ≤ 33*aRoot χ:=by
  have C:|χ|<1:=by simpa [abs_of_pos h.1] using h.2
  have A:=aRoot_range h
  have S:=sRoot_range h
  have T:=tRoot_small h
  have T1:tRoot χ≤1:=T.2.trans A.2.le
  have R1:sqrt (sRoot χ)≤1:=by simpa using sqrt_le_sqrt S.2.le
  have R2:sqrt (tRoot χ)≤1:=by simpa using sqrt_le_sqrt T1
  have Q:sRoot χ+tRoot χ+7+8*sqrt (sRoot χ)+8*sqrt (tRoot χ) ≤ 25:=by linarith [S.2,T1,R1,R2]
  have K:aRoot χ^2 ≤ aRoot χ:=by nlinarith only [mul_nonneg A.1.le (sub_nonneg.mpr A.2.le)]
  constructor
  · exact sub_nonneg.mpr S.2.le
  · rw [critical_root_equation C]
    nlinarith only [mul_le_mul_of_nonneg_left Q A.1.le,K,T.2,pow_nonneg A.1.le 3]

theorem sRoot_limit:Tendsto sRoot (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have L:Tendsto (fun χ=>1-sRoot χ) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    apply squeeze_zero' _ _ (show Tendsto (fun χ=>33*aRoot χ) _ (𝓝 0) from by simpa using aRoot_limit.const_mul (33:ℝ))
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with χ h
      exact (sRoot_bound h).1
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with χ h
      exact (sRoot_bound h).2
  simpa using L.const_sub (1:ℝ)

theorem true_root_gap_ratio:
    Tendsto (fun χ=>(1-sRoot χ)/aRoot χ) (𝓝[<] (1:ℝ)) (𝓝 16):=by
  have S:=continuous_sqrt.continuousAt.tendsto.comp sRoot_limit
  have T:=continuous_sqrt.continuousAt.tendsto.comp tRoot_limit
  have E1:=(tRoot_ratio_limit.add sRoot_limit).add tRoot_limit
  have E2:=((E1.add_const 7).add (S.const_mul 8)).add (T.const_mul 8)
  have G:=(E2.add (aRoot_limit.const_mul 7)).sub (aRoot_limit.pow 2)
  have L:Tendsto (fun χ=>tRoot χ/aRoot χ+sRoot χ+tRoot χ+7+8*sqrt (sRoot χ)+8*sqrt (tRoot χ)+7*aRoot χ-aRoot χ^2)
       (𝓝[<] (1:ℝ)) (𝓝 16):=by norm_num at G ⊢;exact G
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with χ h
  have C:|χ|<1:=by simpa [abs_of_pos h.1] using h.2
  have E:=critical_root_equation C
  have A:=aRoot_range h
  rw [E]
  field_simp [A.1.ne'] <;>ring

#print axioms sRoot_limit
#print axioms true_root_gap_ratio
end AdS5CFT4.Moduli.ChargedLetters
