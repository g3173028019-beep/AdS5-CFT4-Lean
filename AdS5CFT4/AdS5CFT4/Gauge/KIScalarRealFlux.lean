import AdS5CFT4.Gauge.KIScalarStability
/-! Actual real-frequency conserved scalar master flux. The
physical no-log source condition and nonzero normalized
incoming EF amplitude rule out a source-free real mode.
This limited statement does not need the high-k potential sign. -/
noncomputable section
namespace AdS5CFT4.Gauge.KIScalar
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped (workC)
open AdS5CFT4.Gauge.TensorMomentum (clock)
open AdS5CFT4.Gauge.MaxwellStatic (clock_inverse clock_phase_sq black_horizon)
open scoped Topology ComplexConjugate
theorem actual_normalized_R_jet {m:ℝ}(hm:0<m){q:ℂ}{R DR:ℝ→ℂ}
    (O:Original m q (UVfield m R) (UVderiv m R DR)){u:ℝ}(hu:u∈exterior):
    HasDerivAt R (DR u) u:=by
  have D:HasDerivAt (UVfield m R) (UVderiv m R DR u) u:=(O u hu).1
  have N:(H m u:ℂ)≠0:=ofReal_ne_zero.mpr (H_pos hm).ne'
  have E: (fun t:ℝ=>UVfield m R t/(H m t:ℂ))=R:=by
    funext t
    unfold UVfield
    field_simp [ofReal_ne_zero.mpr (H_pos (u:=t) hm).ne']
  have J:=D.div (H_jet m u).ofReal_comp N
  change HasDerivAt (fun t:ℝ=>UVfield m R t/(H m t:ℂ)) _ u at J
  rw [E] at J
  apply J.congr_deriv
  unfold UVfield UVderiv
  push_cast;field_simp [N];ring
theorem actual_physical_KS {m:ℝ}(hm:0<m){q:ℂ}{R DR:ℝ→ℂ}
    (O:Original m q (UVfield m R) (UVderiv m R DR)){u:ℝ}(hu:u∈exterior):
    metricSource m q R DR u=sourceOriginal m (Complex.I*q) u
      ((Real.sqrt u:ℂ)*R u) (deriv (fun t=>(Real.sqrt t:ℂ)*R t) u):=by
  rw [(actual_RS_jet hu.1 (actual_normalized_R_jet hm O hu)).deriv]
  rfl
def EFbalance(m:ℝ)(q:ℂ)(U DU:ℝ→ℂ)(u:ℝ):ℂ:=
   (weight m u:ℂ)*((black u:ℂ)*EFderiv m q U DU u-q*EFfield q U u)
theorem actual_real_work {m:ℝ}{q:ℂ}(hq:q.re=0)(U DU:ℝ→ℂ){u:ℝ}(hu:u∈exterior):
    workC (canon m U DU u)=conj (EFfield q U u)*EFbalance m q U DU u:=by
  have A:U u=clock (-q) u*EFfield q U u:=by
    unfold EFfield;rw [←mul_assoc,clock_inverse,one_mul]
  have B:(canon m U DU u).2=clock (-q) u*EFbalance m q U DU u:=by
    unfold EFbalance
    rw [←EF_canonical_momentum m q U DU hu,←mul_assoc,clock_inverse,one_mul]
  change conj (U u)*(canon m U DU u).2=_
  rw [A,B,map_mul]
  calc _=(conj (clock (-q) u)*clock (-q) u)*
       (conj (EFfield q U u)*EFbalance m q U DU u):=by ring
    _=_:=by rw [clock_phase_sq hq,one_mul]
theorem actual_EF_balance_limit {m:ℝ}(hm:0<m){q:ℂ}{U DU:ℝ→ℂ}{Qh Dh:ℂ}
    (Q:Tendsto (EFfield q U) (𝓝[<] 1) (𝓝 Qh))
    (D:Tendsto (EFderiv m q U DU) (𝓝[<] 1) (𝓝 Dh)):
    Tendsto (EFbalance m q U DU) (𝓝[<] 1) (𝓝 (-(weight m 1:ℂ)*q*Qh)):=by
  have W:Tendsto (fun u:ℝ=>(weight m u:ℂ)) (𝓝[<] 1) (𝓝 (weight m 1:ℂ)):=by
    exact ((weight_log_derivative hm (by norm_num:(0:ℝ)<1)).ofReal_comp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have B:Tendsto (fun u:ℝ=>(black u:ℂ)) (𝓝[<] 1) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp black_horizon
  unfold EFbalance
  have E:=W.mul ((B.mul D).sub (Q.const_mul q))
  simp only [zero_mul,zero_sub] at E
  convert E using 1
  ring
theorem actual_horizon_flux {m:ℝ}(hm:0<m){q:ℂ}(hq:q.re=0){U DU:ℝ→ℂ}{Qh Dh:ℂ}
    (Q:Tendsto (EFfield q U) (𝓝[<] 1) (𝓝 Qh))
    (D:Tendsto (EFderiv m q U DU) (𝓝[<] 1) (𝓝 Dh)):
    Tendsto (fun u=>(workC (canon m U DU u)).im) (𝓝[<] 1)
      (𝓝 (-(weight m 1)*q.im*Euclidean.absSq Qh)):=by
  have C:Tendsto (fun u=>conj (EFfield q U u)) (𝓝[<] 1) (𝓝 (conj Qh)):=
    Complex.continuous_conj.continuousAt.tendsto.comp Q
  have E:=C.mul (actual_EF_balance_limit hm Q D)
  have H:conj Qh*(-(weight m 1:ℂ)*q*Qh)= -(weight m 1:ℂ)*q*(Euclidean.absSq Qh:ℂ):=by
    rw [←AdS5CFT4.Gauge.MaxwellStatic.General.conj_sq Qh];ring
  rw [H] at E
  have L:Tendsto (fun u=>workC (canon m U DU u)) (𝓝[<] 1)
      (𝓝 (-(weight m 1:ℂ)*q*(Euclidean.absSq Qh:ℂ))):=by
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with u hx hu
    exact (actual_real_work hq U DU ⟨hu,hx⟩).symm
  simpa [Function.comp_def,Complex.mul_im,Complex.mul_re] using Complex.continuous_im.continuousAt.tendsto.comp L
theorem no_real_KI_mode {m:ℝ}(hm:0<m){q:ℂ}(hq:q.re=0)(qn:q.im≠0){R DR:ℝ→ℂ}{A B Qh Dh:ℂ}
    (O:Original m q (UVfield m R) (UVderiv m R DR))
    (F:Tendsto (fun u:ℝ=>R u-B*(Real.log u:ℂ)) (𝓝[>] 0) (𝓝 A))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] (0:ℝ)) (𝓝 B))
    (S:Tendsto (metricSource m q R DR) (𝓝[>] 0) (𝓝 0))
    (Q:Tendsto (EFfield q (UVfield m R)) (𝓝[<] 1) (𝓝 Qh))
    (P:Tendsto (EFderiv m q (UVfield m R) (UVderiv m R DR)) (𝓝[<] 1) (𝓝 Dh))
    (n:Qh≠0):False:=by
  have B0:=actual_physical_log_condition hm q F D S
  rw [B0] at F D
  simp only [zero_mul,sub_zero] at F
  let W:=canon m (UVfield m R) (UVderiv m R DR)
  have L:=actual_canonical hm O
  have UV:Tendsto (fun u=>(workC (W u)).im) (𝓝[>] 0) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp (actual_UV_work hm F D)
  have IR:=actual_horizon_flux hm hq Q P
  have H(u:ℝ)(hu:u∈exterior):(workC (W u)).im=-(weight m 1)*q.im*Euclidean.absSq Qh:=by
    have E:Tendsto (fun t=>(workC (W t)).im) (𝓝[<] 1) (𝓝 ((workC (W u)).im)):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with t ht tp
      exact AdS5CFT4.Gauge.MaxwellStatic.General.real_flux_constant hq L hu ⟨tp,ht⟩
    exact tendsto_nhds_unique E IR
  have F1:Tendsto (fun t=>(workC (W t)).im) (𝓝[>] 0) (𝓝 (-(weight m 1)*q.im*Euclidean.absSq Qh)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with t tp ht
    exact (H t ⟨tp,ht⟩).symm
  have E:=tendsto_nhds_unique F1 UV
  exact n (Euclidean.absSq_eq_zero ((mul_eq_zero.mp E).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (weight_pos hm (by norm_num:(0:ℝ)<1)).ne') qn)))
#print axioms actual_physical_KS
#print axioms actual_horizon_flux
#print axioms no_real_KI_mode
end AdS5CFT4.Gauge.KIScalar
