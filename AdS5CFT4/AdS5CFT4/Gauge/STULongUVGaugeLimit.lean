import AdS5CFT4.Gauge.STULongUVGaugeRead
import AdS5CFT4.Gauge.STULongUVDirichlet
/-! Actual UV limit of the physical metric/axion/scalar gauge
invariants, using the proven O(t^-1/2) state estimate. The
metric source is the sound quotient; the finite electric
response differs by the exact metric-source contact. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem actual_uv_t2_zero{y:ℝ→State15}{C δ:ℝ}(Cp:0≤C)(dp:0<δ)
    (G:∀t∈Ioo 0 δ,‖y t‖≤C/sqrt t)(i:Fin 15):
    Tendsto (fun t:ℝ=>(t:ℂ)^2*y t i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have T:Tendsto (fun t:ℝ=>C*t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have I:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=continuousAt_id.continuousWithinAt.tendsto
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul I
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ T
  filter_upwards [Ioo_mem_nhdsGT (lt_min dp (by norm_num:(0:ℝ)<1))] with t ht
  have tp:0<t:=ht.1
  have tδ:t<δ:=ht.2.trans_le (min_le_left ..)
  have t1:t<1:=ht.2.trans_le (min_le_right ..)
  have R:‖y t i‖≤C/sqrt t:=(norm_le_pi_norm (y t) i).trans (G t ⟨tp,tδ⟩)
  have S:t≤sqrt t:=by nlinarith [sqrt_nonneg t,sq_sqrt tp.le,mul_nonneg tp.le (sub_nonneg.mpr t1.le)]
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
  calc
    _ ≤ t^2*(C/sqrt t):=mul_le_mul_of_nonneg_left R (sq_nonneg t)
    _ ≤ _ := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (sqrt_pos.mpr tp)).mpr
      nlinarith [mul_le_mul_of_nonneg_left S (mul_nonneg Cp tp.le)]
theorem physical_uv_component_limits(Q:Charge)(M:ℝ):
    Tendsto (fun t:ℝ=>(physicalUV Q M t).A/(physicalUV Q M t).C) (𝓝[>] 0) (𝓝 1)∧
    Tendsto (fun t:ℝ=>(physicalUV Q M t).C) (𝓝[>] 0) (𝓝 1)∧
    Tendsto (fun t:ℝ=>(physicalUV Q M t).α/(physicalUV Q M t).Bp) (𝓝[>] 0) (𝓝 6)∧
    Tendsto (fun t:ℝ=>(physicalUV Q M t).γ/(physicalUV Q M t).Bp) (𝓝[>] 0) (𝓝 6):=by
  have H:=physical_uv_analytic Q M
  have C:(physicalUV Q M 0).C≠0:=by simp [physical_uv_zero]
  have P:(physicalUV Q M 0).Bp≠0:=by simp [physical_uv_zero]
  have A:=(H.A.div H.C C).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have B:=H.C.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have R:=(H.α.div H.Bp P).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have T:=(H.γ.div H.Bp P).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  change Tendsto (fun t:ℝ=>(physicalUV Q M t).A/(physicalUV Q M t).C) _ _ at A
  change Tendsto (fun t:ℝ=>(physicalUV Q M t).α/(physicalUV Q M t).Bp) _ _ at R
  change Tendsto (fun t:ℝ=>(physicalUV Q M t).γ/(physicalUV Q M t).Bp) _ _ at T
  refine ⟨?_,?_,?_,?_⟩
  · simpa [physical_uv_zero] using A
  · simpa [physical_uv_zero] using B
  · simpa [physical_uv_zero] using R
  · simpa [physical_uv_zero] using T
theorem actual_uv_sound_limit(Q:Charge)(M:ℝ)(s p:ℂ){y:ℝ→State15}{src:UVSources}
    (S:Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (B:Tendsto (fun t:ℝ=>(t:ℂ)^2*y t 3) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun t:ℝ=>uvSound (physicalUV Q M t) (t:ℂ) s p (y t))
      (𝓝[>] 0) (𝓝 (physicalSource s p src 0)):=by
  obtain ⟨A,C,α,γ⟩:=physical_uv_component_limits Q M
  have U:Tendsto (fun t=>y t 0) (𝓝[>] (0:ℝ)) (𝓝 (src 0)):=tendsto_pi_nhds.mp S (0:Fin 8)
  have V:Tendsto (fun t=>y t 1) (𝓝[>] (0:ℝ)) (𝓝 (src 1)):=tendsto_pi_nhds.mp S (1:Fin 8)
  have W:Tendsto (fun t=>y t 2) (𝓝[>] (0:ℝ)) (𝓝 (src 2)):=tendsto_pi_nhds.mp S (2:Fin 8)
  have T0:Tendsto (fun t:ℝ=>uvFixT (physicalUV Q M t) (t:ℂ) (y t)) (𝓝[>] 0) (𝓝 (src 0)):=by
    have T:=U.sub (α.mul B)
    simpa [uvFixT,mul_assoc] using T
  have Z0:Tendsto (fun t:ℝ=>uvFixZ (physicalUV Q M t) (t:ℂ) (y t)) (𝓝[>] 0) (𝓝 (src 2)):=by
    have T:=W.sub (γ.mul B)
    simpa [uvFixZ,mul_assoc] using T
  have G:=((A.neg.mul_const (p^2)).mul T0).add (Z0.const_mul (s^2))
  have E:=((V.const_mul (2*s*p)).div C (by norm_num: (1:ℂ)≠0))
  convert G.sub E using 1 <;> first | rfl | simp [uvSound,physicalSource,soundSource] <;> ring
theorem actual_uv_axion_finite_limit(Q:Charge)(M:ℝ)(p:ℂ){y:ℝ→State15}{src:UVSources}{resp:UVResponses}
    (S:Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 src))
    (B:Tendsto (fun t:ℝ=>(t:ℂ)^2*y t 3) (𝓝[>] 0) (𝓝 0))
    (R:Tendsto (uvFiniteResponse y src) (𝓝[>] (0:ℝ)) (𝓝 resp))(i:N):
    Tendsto (fun t:ℝ=>uvAxion (physicalUV Q M t) (t:ℂ) p (y t) i-(Real.log t:ℂ)*src (i.addNat 5))
      (𝓝[>] (0:ℝ)) (𝓝 (resp (i.addNat 2)-(-2*(sqrt (M*Q i):ℝ):ℂ)/(2*p)*src 2)):=by
  have γ:=(physical_uv_component_limits Q M).2.2.2
  have W:Tendsto (fun t=>y t 2) (𝓝[>] (0:ℝ)) (𝓝 (src 2)):=tendsto_pi_nhds.mp S (2:Fin 8)
  have Z:Tendsto (fun t:ℝ=>uvFixZ (physicalUV Q M t) (t:ℂ) (y t)) (𝓝[>] 0) (𝓝 (src 2)):=by
    simpa [uvFixZ,mul_assoc] using W.sub (γ.mul B)
  have T:=tendsto_pi_nhds.mp R (i.addNat 2)
  apply (T.sub (Z.const_mul ((-2*(sqrt (M*Q i):ℝ):ℂ)/(2*p)))).congr
  intro t
  fin_cases i <;>norm_num [uvFiniteResponse,uvAxion,uvResponseRead,uvSourceTail,longOfState,physicalUV,Pi.sub_apply,Pi.smul_apply,Complex.real_smul,Fin.addNat] <;>ring
#print axioms actual_uv_sound_limit
#print axioms actual_uv_axion_finite_limit
end AdS5CFT4.Gauge.STULongDual
