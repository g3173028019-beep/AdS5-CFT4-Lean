import AdS5CFT4.Protected.S5PoissonMeasuredMass

/-! Exact angular test readout by the positive measured Poisson kernel.
Each genuine homogeneous harmonic H_J is reproduced as r^J H_J(s)
by the original integral. This applies to all harmonic tests, not
only a zonal or highest-weight state. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.Poisson
open Complex Finset MeasureTheory Set Filter RoundFive KK.Polarization RoundFive.GeneralMoment TenGreen.Zonal MvPolynomial
open scoped BigOperators ComplexConjugate Topology

theorem actual_harmonic_test{r:ℝ}(hr:0<r)(h1:r<1)(s:S)(j:ℕ)(H:P)(HH:H.IsHomogeneous j)(HL:lap H=0):
 (∫t:S,(kernel r s t:ℂ)*eval (real6 t) H ∂angular)=(r:ℂ)^j*eval (real6 s) H:=by
 let F:=fun k:ℕ=>fun t:S=>(r:ℂ)^k*conj (projector s t k)*eval (real6 t) H
 let M:=‖evalCF H‖
 let B:=fun k:ℕ=>fun _:S=>‖(r:ℂ)^k*projector s s k‖*M
 have Hcont:Continuous (fun t:S=>eval (real6 t) H):=by simp_rw [←evalCF_at];exact (evalCF H).continuous
 have A:=hasSum_integral_of_dominated_convergence (μ:=angular) (F:=F) (f:=fun t:S=>(kernel r s t:ℂ)*eval (real6 t) H) B
  (fun k=>((continuous_const.mul (Complex.continuous_conj.comp (projector_continuous s k))).mul Hcont).aestronglyMeasurable)
  (fun k=>Eventually.of_forall fun t=>by
   unfold B F;simp only [norm_mul,Complex.norm_conj]
   apply mul_le_mul
   · exact mul_le_mul_of_nonneg_left (projector_bound s t k) (norm_nonneg _)
   · rw [←evalCF_at];exact ContinuousMap.norm_coe_le_norm _ _
   · exact norm_nonneg _
   · positivity)
  (Eventually.of_forall fun _=>((actual_series hr h1 s s).summable.norm.mul_right M))
  (by unfold B;exact integrable_const _)
  (Eventually.of_forall fun t=>by
   have L:=Complex.hasSum_conj'.mpr (actual_series hr h1 s t)
   simp only [Complex.conj_ofReal,map_mul,map_pow] at L
   exact L.mul_right _)
 have E(k:ℕ):(∫t:S,F k t ∂angular)=if k=j then (r:ℂ)^j*eval (real6 s) H else 0:=by
  unfold F;simp_rw [mul_assoc]
  rw [integral_const_mul,projector_all_degrees s k j H HH HL]
  by_cases h:k=j
  · subst k;simp
  · simp [h,Ne.symm h]
 simp_rw [E] at A
 exact A.unique (hasSum_ite_eq j ((r:ℂ)^j*eval (real6 s) H))

theorem genuine_harmonic_limit(s:S)(j:ℕ)(H:P)(HH:H.IsHomogeneous j)(HL:lap H=0):
 Tendsto (fun r:ℝ=>∫t:S,(kernel r s t:ℂ)*eval (real6 t) H ∂angular) (𝓝[<]1)
 (𝓝 (eval (real6 s) H)):=by
 have C:Continuous (fun r:ℝ=>(r:ℂ)^j*eval (real6 s) H):=by fun_prop
 have H':Tendsto _ (𝓝[<](1:ℝ)) _:=C.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 simp at H'
 apply H'.congr'
 filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with r h₁ h₀
 exact (actual_harmonic_test h₀ h₁ s j H HH HL).symm

#print axioms actual_harmonic_test
#print axioms genuine_harmonic_limit
end AdS5CFT4.Protected.S5Packet.Poisson
