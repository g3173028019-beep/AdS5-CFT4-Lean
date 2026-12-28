import AdS5CFT4.Gauge.STULongNeutralMaximum
import AdS5CFT4.Gauge.STULongNeutralHorizonRead
import AdS5CFT4.Gauge.STULongUVGaugeLimit
/-! The neutral sound variable has actual zero source at the
UV and zero ingoing horizon value. Its phase-normalized
horizon limit is exactly −88 times the physical breathing
seed, so no physical metric mode is missed by using Z. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem neutral_sound_uv_zero{u:ℝ→State15}{src:UVSources}
    (J:∀r:ℝ,1<r→HasDerivAt u (physSlope (0:Charge) 1 (fun i=>le_rfl) 2 4 (r,u r)) r)
    (S:Tendsto (fun t=>uvSourceRead (uvPhysicalState u t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (Z:physicalSource 2 (I*4) src=0):
    Tendsto (fun t:ℝ=>nZ (t:ℂ) (uvPhysicalState u t)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hp:(0:ℝ)<1:=by norm_num
  have qp:∀i:N,0≤(0:Charge) i:=fun _=>le_rfl
  have temp:0<2+STUTensor.s1 (0:Charge) 1-STUTensor.s3 (0:Charge) 1:=by
    norm_num [STUTensor.s1,STUTensor.s3,STUTensor.a]
  have hs:(0:ℝ)<(2:ℂ).re:=by norm_num
  have hk:(4:ℝ)≠0:=by norm_num
  obtain ⟨C,δ,Cp,dp,_,G⟩:=actual_global_uv_growth hp qp temp hs hk u J
  have B:=actual_uv_t2_zero Cp.le dp (fun t ht=>G t ht.1 ht.2) 3
  have V:=actual_uv_sound_limit (0:Charge) 1 2 (I*4) S B
  rw [show physicalSource 2 (I*4) src 0=0 from congrFun Z (0:Fin 6)] at V
  apply V.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with t ht
  exact nZ_actual_gauge t (neutral_notzero ht.1 ht.2).1 (uvPhysicalState u t)
theorem neutral_sound_hor_zero{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ))):
    Tendsto (fun t:ℝ=>nZ (t:ℂ) (uvPhysicalState u t)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have U:=neutral_weight_nonneg_limit dp Y M 0 (Or.inl rfl)
  have V:=neutral_weight_nonneg_limit dp Y M 1 (Or.inr rfl)
  have W:=neutral_weight_nonneg_limit dp Y M 2 (Or.inr rfl)
  have B:=neutral_weight_nonneg_limit dp Y M 3 (Or.inl rfl)
  have A:ContinuousAt (fun t:ℝ=>nBlack (t:ℂ)) 1:=by unfold nBlack;fun_prop
  have E:ContinuousAt (fun t:ℝ=>32*(t:ℂ)^6-120*(t:ℂ)^2) 1:=by fun_prop
  have T:=(A.continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto).const_mul (16:ℂ)
  have R:=(E.continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto).mul B
  have C:=(((T.mul U).sub (V.const_mul (16*I))).add (W.const_mul 4)).add R
  simp only [mul_zero,sub_zero,add_zero] at C
  exact C
theorem neutral_sound_hor_seed{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ))):
    Tendsto (fun t:ℝ=>nZ (t:ℂ) (uvPhysicalState u t)/nPhase t)
      (𝓝[<] (1:ℝ)) (𝓝 (-88*y 0 3)):=by
  have U:=neutral_weight_zero_read dp Y M 0 rfl
  have V:=neutral_weight_one_read dp Y M 1 rfl
  have W:=neutral_weight_one_read dp Y M 2 rfl
  have B:=neutral_weight_zero_read dp Y M 3 rfl
  have A:ContinuousAt (fun t:ℝ=>nBlack (t:ℂ)) 1:=by unfold nBlack;fun_prop
  have E:ContinuousAt (fun t:ℝ=>32*(t:ℂ)^6-120*(t:ℂ)^2) 1:=by fun_prop
  have T:=(A.continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto).const_mul (16:ℂ)
  have R:=(E.continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto).mul B
  have C:=(((T.mul U).sub (V.const_mul (16*I))).add (W.const_mul 4)).add R
  have F:nBlack (1:ℂ)=0:=by norm_num [nBlack]
  simp only [F,mul_zero,zero_mul,sub_zero,add_zero,ofReal_one,one_pow,mul_one] at C
  have R0:(32:ℂ)-120=-88:=by norm_num
  rw [R0] at C
  simp only [zero_add] at C
  apply C.congr
  intro t
  unfold nZ
  ring
theorem neutral_sound_seed_zero{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))
    (J:∀r:ℝ,1<r→HasDerivAt u (physSlope (0:Charge) 1 (fun i=>le_rfl) 2 4 (r,u r)) r)
    {src:UVSources}(S:Tendsto (fun t=>uvSourceRead (uvPhysicalState u t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (Z:physicalSource 2 (I*4) src=0):y 0 3=0:=by
  have L:=neutral_sound_uv_zero J S Z
  have R:=neutral_sound_hor_zero dp Y M
  have D:=neutral_uv_ode u J
  have N:=sound_nonzero_excluded L R (fun t ht=>actual_neutral_sound_ode D ht)
  have H:=neutral_sound_hor_seed dp Y M
  have G:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),nZ (t:ℂ) (uvPhysicalState u t)/nPhase t=0:=by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with t ht
    rw [N t ht,zero_div]
  have E:=tendsto_nhds_unique_of_eventuallyEq H tendsto_const_nhds G
  exact (mul_eq_zero.mp E).resolve_left (by norm_num)
#print axioms neutral_sound_seed_zero
end AdS5CFT4.Gauge.STULongDual
