import AdS5CFT4.Gauge.KIScalarAllStability
/-! Zero frequency is not covered by the frequency-weighted
work in all_momentum_no_growing. The same strictly positive c
now excludes stationary normalizable scalar graviton zero
modes with a finite regular horizon derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIAll
open Real Complex Filter Set
open scoped Topology ComplexConjugate
namespace General
theorem no_static {a b c:ℝ→ℝ}{W:ℝ→UP}(D:Solves a b c 0 W)
    (ha:∀s∈exterior,0<a s)(hc:∀s∈exterior,0<c s)
    (UV:Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (IR:Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0)):
    ∀s∈exterior,W s=0:=by
  -- Same static real work: split the positive c into two positive
  -- halves to instantiate the proved weighted identity at q=1.
  have E:Solves a (fun s=>c s/2) (fun s=>c s/2) 1 W:=by
    intro s hs
    apply (D s hs).congr_deriv
    unfold row
    push_cast
    congr 1 <;> ring
  exact no_growth (by norm_num:(0:ℝ)<(1:ℂ).re) E ha
    (fun s hs=>half_pos (hc s hs)) (fun s hs=>(half_pos (hc s hs)).le) UV IR
end General
theorem static_IR_work {m:ℝ}(hm:0<m){U DU:ℝ→ℂ}{Qh Dh:ℂ}
    (Q:Tendsto U (𝓝[<] 1) (𝓝 Qh))
    (D:Tendsto DU (𝓝[<] 1) (𝓝 Dh)):
    Tendsto (fun u=>workC (canon m U DU u)) (𝓝[<] 1) (𝓝 0):=by
  have W:Tendsto (fun u:ℝ=>(weight m u:ℂ)) (𝓝[<] 1) (𝓝 (weight m 1:ℂ)):=by
    have E:=((weight_log_derivative hm (show (0:ℝ)<1 by norm_num)).ofReal_comp).continuousAt
    exact E.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun u:ℝ=>(black u:ℂ)) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp black_horizon
  have J:Tendsto (fun u=>(canon m U DU u).2) (𝓝[<] 1) (𝓝 0):=by
    simpa only [canon,Complex.ofReal_mul,zero_mul] using (B.mul W).mul D
  have G:Tendsto (fun u=>conj (U u)) (𝓝[<] 1) (𝓝 (conj Qh)):=by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp Q
  simpa only [workC,canon,mul_zero] using G.mul J
theorem all_momentum_no_static {m:ℝ}(hm:0<m){R DR:ℝ→ℂ}{A B Qh Dh:ℂ}
    (O:Original m 0 (UVfield m R) (UVderiv m R DR))
    (F:Tendsto (fun u:ℝ=>R u-B*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 A))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] 0) (𝓝 B))
    (S:Tendsto (metricSource m 0 R DR) (𝓝[>] 0) (𝓝 0))
    (Q:Tendsto (UVfield m R) (𝓝[<] 1) (𝓝 Qh))
    (J:Tendsto (UVderiv m R DR) (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(Real.sqrt u:ℂ)*R u=0:=by
  have B0:=actual_physical_log_condition hm 0 F D S
  rw [B0] at F D
  simp only [zero_mul,sub_zero] at F
  let W:=canon m (UVfield m R) (UVderiv m R DR)
  have C:=transform_actual hm (actual_canonical hm O)
  have U1:Tendsto (fun u=>(W u).1) (𝓝[>] 0) (𝓝 ((m:ℂ)*A)):=UV_H.mul F
  have E1:=actual_transformed_work_endpoint hm U1 (actual_UV_work hm F D) (correction_zero_UV hm)
  have E2:=actual_transformed_work_endpoint (W:=W) hm Q (static_IR_work hm Q J) (correction_zero_IR hm)
  have N:=General.no_static C
    (fun u hu=>one_div_pos.mpr (all_positive_weights hm hu).1)
    (fun u hu=>(all_positive_weights hm hu).2.2) E1 E2
  intro u hu
  have Z:=congrArg Prod.fst (N u hu)
  change (UVfield m R u)/(v m u:ℂ)=0 at Z
  have U:=(div_eq_zero_iff.mp Z).resolve_right (ofReal_ne_zero.mpr (v_pos hm u).ne')
  rw [←actual_original_UV hm R]
  unfold originalField
  rw [U,mul_zero]
#print axioms General.no_static
#print axioms all_momentum_no_static
end AdS5CFT4.Gauge.KIAll
