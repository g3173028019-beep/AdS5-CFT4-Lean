import AdS5CFT4.Gauge.KIScalarAllBoundary
/-! ALL finite real nonzero-momentum neutral black D3 scalar
graviton modes: exact positive transformed canonical work,
actual RWZ–KS zero metric source, actual no-log UV and
incoming EF horizon. The KI master reduction and controlled
Frobenius endpoint class are explicit hypotheses, as in the
previous proof. This is not full nonlinear PDE stability. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIAll
open Real Complex Filter Set
open scoped Topology ComplexConjugate
theorem z2_log_zero:Tendsto (fun z:ℝ=>z^2*Real.log z) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:=tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<2 by norm_num)
  simpa only [Real.rpow_two,mul_comm] using L
theorem actual_log_power {R:ℝ→ℂ}{A B:ℂ}
    (F:Tendsto (fun u:ℝ=>R u-B*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 A)):
    Tendsto (fun u:ℝ=>(u:ℂ)^2*R u) (𝓝[>] 0) (𝓝 0):=by
  have P:Tendsto (fun u:ℝ=>(u:ℂ)^2) (𝓝[>] 0) (𝓝 0):=by
    have G:ContinuousAt (fun u:ℝ=>(u:ℂ)^2) 0:=by fun_prop
    simpa using G.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have L:Tendsto (fun u:ℝ=>(u:ℂ)^2*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      z2_log_zero
  have Q:=(P.mul F).add (L.const_mul B)
  simp only [zero_mul,mul_zero,add_zero] at Q
  apply Q.congr
  intro u;ring
def metricSource(m:ℝ)(q:ℂ)(R DR:ℝ→ℂ)(u:ℝ):ℂ:=
  sourceOriginal m (Complex.I*q) u ((Real.sqrt u:ℂ)*R u)
    (R u/(2*(Real.sqrt u:ℂ))+(Real.sqrt u:ℂ)*DR u)
theorem actual_physical_log_condition {m:ℝ}(hm:0<m)(q:ℂ){R DR:ℝ→ℂ}{A B:ℂ}
    (F:Tendsto (fun u:ℝ=>R u-B*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 A))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] (0:ℝ)) (𝓝 B))
    (S:Tendsto (metricSource m q R DR) (𝓝[>] 0) (𝓝 0)):B=0:=by
  have T:Tendsto (sourceReduced m (Complex.I*q) R DR) (𝓝[>] 0) (𝓝 0):=by
    apply S.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact actual_master_source hm (show 0<u from hu) (Complex.I*q) (R u) (DR u)
  exact actual_no_log_source hm (Complex.I*q) (actual_log_power F) D T
def correction(m u:ℝ):ℝ:=pv m u/v m u
theorem correction_cont {m:ℝ}(hm:0<m):Continuous (correction m):=by
  have CH:Continuous (H m):=by unfold H;fun_prop
  have N:∀u:ℝ,(H m u)^2≠0:=fun u=>pow_ne_zero 2 (H_pos (u:=u) hm).ne'
  have W:Continuous (weight m):=continuous_id.div (CH.pow 2) N
  have B:Continuous black:=by unfold black;fun_prop
  have D:Continuous (dv m):=by unfold dv;fun_prop
  have V:Continuous (v m):=by unfold v;fun_prop
  exact ((B.mul W).mul D).div V (fun u=>(v_pos hm u).ne')
theorem correction_zero_UV {m:ℝ}(hm:0<m):
    Tendsto (fun u:ℝ=>(correction m u:ℂ)) (𝓝[>] 0) (𝓝 0):=by
  have E:correction m 0=0:=by simp [correction,pv,dv]
  have A: Tendsto (correction m) (𝓝[>] 0) (𝓝 0):=by
    have D: Tendsto (correction m) (𝓝[>] 0) (𝓝 (correction m 0)):=
      (correction_cont hm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [E] at D
    exact D
  have B:=Complex.continuous_ofReal.continuousAt (x:=0)
  simpa [Function.comp_def] using B.tendsto.comp A
theorem correction_zero_IR {m:ℝ}(hm:0<m):
    Tendsto (fun u:ℝ=>(correction m u:ℂ)) (𝓝[<] 1) (𝓝 0):=by
  have E:correction m 1=0:=by simp [correction,pv,p,black]
  have A:Tendsto (correction m) (𝓝[<] 1) (𝓝 0):=by
    rw [←E]
    exact (correction_cont hm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have B:=Complex.continuous_ofReal.continuousAt (x:=0)
  simpa [Function.comp_def] using B.tendsto.comp A
theorem actual_transformed_work_endpoint {m:ℝ}(hm:0<m){l:Filter ℝ}{W:ℝ→UP}{A:ℂ}
    (F:Tendsto (fun u=>(W u).1) l (𝓝 A))
    (old:Tendsto (fun u=>workC (W u)) l (𝓝 0))
    (N:Tendsto (fun u:ℝ=>(correction m u:ℂ)) l (𝓝 0)):
    Tendsto (fun u=>workC (transform m (W u) u)) l (𝓝 0):=by
  have C:Continuous (fun z:ℂ=>(absSq z:ℂ)):=Complex.continuous_ofReal.comp (by unfold absSq;fun_prop)
  have E:=C.continuousAt (x:=A)
  have B:=old.sub (N.mul (E.tendsto.comp F))
  simp only [zero_mul,sub_zero] at B
  apply B.congr
  intro u
  exact (actual_work_change hm (W u)).symm
theorem actual_IR_field_limit {q:ℂ}(hq:0<q.re){U:ℝ→ℂ}{Qh:ℂ}
    (Q:Tendsto (EFfield q U) (𝓝[<] 1) (𝓝 Qh)):
    Tendsto U (𝓝[<] 1) (𝓝 0):=by
  have E:=(clock_inverse_decay hq).mul Q
  simp only [zero_mul] at E
  apply E.congr
  intro u
  unfold EFfield
  rw [←mul_assoc,clock_inverse,one_mul]
theorem all_momentum_no_growing {m:ℝ}(hm:0<m){q:ℂ}(hq:0<q.re){R DR:ℝ→ℂ}{A B Qh Dh:ℂ}
    (O:Original m q (UVfield m R) (UVderiv m R DR))
    (F:Tendsto (fun u:ℝ=>R u-B*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 A))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] (0:ℝ)) (𝓝 B))
    (S:Tendsto (metricSource m q R DR) (𝓝[>] 0) (𝓝 0))
    (Q:Tendsto (EFfield q (UVfield m R)) (𝓝[<] 1) (𝓝 Qh))
    (J:Tendsto (EFderiv m q (UVfield m R) (UVderiv m R DR)) (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(Real.sqrt u:ℂ)*R u=0:=by
  have B0:=actual_physical_log_condition hm q F D S
  rw [B0] at F D
  simp only [zero_mul,sub_zero] at F
  let W:=canon m (UVfield m R) (UVderiv m R DR)
  have C:=transform_actual hm (actual_canonical hm O)
  have U1: Tendsto (fun u=>(W u).1) (𝓝[>] (0:ℝ)) (𝓝 ((m:ℂ)*A)):=UV_H.mul F
  have U2: Tendsto (fun u=>(W u).1) (𝓝[<] (1:ℝ)) (𝓝 0):=actual_IR_field_limit hq Q
  have E1:=actual_transformed_work_endpoint hm U1 (actual_UV_work hm F D) (correction_zero_UV hm)
  have E2:=actual_transformed_work_endpoint hm U2 (actual_IR_work hm hq Q J) (correction_zero_IR hm)
  have N:=General.no_growth hq C
    (fun u hu=>one_div_pos.mpr (all_positive_weights hm hu).1)
    (fun u hu=>(all_positive_weights hm hu).2.1)
    (fun u hu=>(all_positive_weights hm hu).2.2.le)
    E1 E2
  intro u hu
  have Z:=congrArg Prod.fst (N u hu)
  change (UVfield m R u)/(v m u:ℂ)=0 at Z
  have U:= (div_eq_zero_iff.mp Z).resolve_right (ofReal_ne_zero.mpr (v_pos hm u).ne')
  rw [←actual_original_UV hm R]
  unfold originalField
  rw [U,mul_zero]
#print axioms actual_transformed_work_endpoint
#print axioms all_momentum_no_growing
end AdS5CFT4.Gauge.KIAll
