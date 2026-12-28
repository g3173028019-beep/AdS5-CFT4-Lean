import AdS5CFT4.Gauge.MaxwellPhysicalFlux
import AdS5CFT4.Gauge.ShearEuclHorizon
/-! Actual physical incoming EF-regular and zero-source normalizable
boundary work conditions. Transverse source is the potential;
longitudinal zero electric source is a condition on the charge
momentum, not on the charge itself. Regular finite EF value and
derivative give the horizon conditions. These establish exclusion
of growing and nonzero-real-frequency source-free incoming modes,
not global existence or completeness of the retarded BVP. -/
noncomputable section
namespace AdS5CFT4.Gauge.MaxwellStatic
open Real Complex Set Filter
open scoped Topology ComplexConjugate
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency (exterior UP)
open AdS5CFT4.Gauge.ShearSpectral.Euclidean (half_decay T_horizon)
open AdS5CFT4.Gauge.TensorMomentum (clock)
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped (workC)
def EFcanon(q:ℂ)(W:ℝ→UP)(s:ℝ):ℂ:=clock q s*(W s).2
def chargeSource(q:ℂ)(W:ℝ→UP)(s:ℝ):ℂ:=
   (s:ℂ)*(q*EFfield q W s-(black s:ℂ)*EFderiv true q W s)
theorem clock_inverse(q:ℂ)(s:ℝ):clock (-q) s*clock q s=1:=by
  unfold clock
  rw [←Complex.exp_add,show (-q)*(T s:ℂ)+q*(T s:ℂ)=0 by ring,Complex.exp_zero]
theorem clock_uv(q:ℂ):Tendsto (clock q) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have C:ContinuousAt T 0:=(dT (s:=0) (by norm_num)).continuousAt
  have E:ContinuousAt (clock q) 0:=(Complex.continuous_exp.continuousAt.comp
      (continuous_const.continuousAt.mul ((Complex.continuous_ofReal.continuousAt).comp C)))
  simpa [clock,T0] using E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem clock_inverse_decay {q:ℂ}(hq:0<q.re):
    Tendsto (clock (-q)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (half_decay hq).congr
  intro s
  simp [clock,Complex.norm_exp,Complex.mul_re]
theorem field_restore(q:ℂ)(W:ℝ→UP)(s:ℝ):(W s).1=clock (-q) s*EFfield q W s:=by
  unfold EFfield;rw [←mul_assoc,clock_inverse,one_mul]
theorem momentum_restore(q:ℂ)(W:ℝ→UP)(s:ℝ):(W s).2=clock (-q) s*EFcanon q W s:=by
  unfold EFcanon;rw [←mul_assoc,clock_inverse,one_mul]
theorem balance_restore(L:Bool)(q:ℂ)(W:ℝ→UP){s:ℝ}(hs:s∈exterior):
    (W s).2=clock (-q) s*EFbalance L q W s:=by
  rw [actual_EF_balance L q W hs,←mul_assoc,clock_inverse,one_mul]
theorem weight_horizon(L:Bool):Tendsto (weight L) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  cases L
  · unfold weight;simp only [Bool.false_eq_true,if_false]
    have J:Tendsto (fun t:ℝ=>t) (𝓝 1) (𝓝 1):=tendsto_id
    simpa using (J.inv₀ (by norm_num:(1:ℝ)≠0)).mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  · unfold weight;simp only [if_true]
    exact tendsto_id.mono_left nhdsWithin_le_nhds
theorem black_horizon:Tendsto black (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:ContinuousAt black 1:=by unfold black;fun_prop
  have B:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simpa [black] using B
theorem balance_limit {L:Bool}{q:ℂ}{W:ℝ→UP}{Fh Dh:ℂ}
    (F:Tendsto (EFfield q W) (𝓝[<] (1:ℝ)) (𝓝 Fh))
    (D:Tendsto (EFderiv L q W) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    Tendsto (EFbalance L q W) (𝓝[<] (1:ℝ)) (𝓝 (-q*Fh)):=by
  have w:Tendsto (fun s:ℝ=>(weight L s:ℂ)) (𝓝[<] 1) (𝓝 1):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp (weight_horizon L))
  have b:Tendsto (fun s:ℝ=>(black s:ℂ)) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp black_horizon)
  unfold EFbalance
  simpa only [Complex.ofReal_mul,mul_zero,zero_mul,one_mul,zero_sub,neg_mul] using
    ((w.mul b).mul D).sub ((w.mul_const q).mul F)
theorem physical_UHP_horizon {L:Bool}{q:ℂ}(hq:0<q.re){W:ℝ→UP}{Fh Dh:ℂ}
    (F:Tendsto (EFfield q W) (𝓝[<] (1:ℝ)) (𝓝 Fh))
    (D:Tendsto (EFderiv L q W) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have A:=clock_inverse_decay hq
  have U:Tendsto (fun s=>(W s).1) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=A.mul F;simp only [zero_mul] at E
    apply E.congr;intro s;exact (field_restore q W s).symm
  have V:Tendsto (fun s=>(W s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have E:=A.mul (balance_limit F D);simp only [zero_mul] at E
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with s hs sp
    exact (balance_restore L q W ⟨sp,hs⟩).symm
  have C:Tendsto (fun s=>conj (W s).1) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_conj.continuousAt.tendsto.comp U)
  simpa only [workC,zero_mul] using C.mul V
theorem physical_uv_transverse {q:ℂ}{W:ℝ→UP}{Jb:ℂ}
    (F:Tendsto (EFfield q W) (𝓝[>] (0:ℝ)) (𝓝 0))
    (J:Tendsto (EFcanon q W) (𝓝[>] (0:ℝ)) (𝓝 Jb)):
    Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:=clock_uv (-q)
  have U:Tendsto (fun s=>(W s).1) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=A.mul F;simp only [mul_zero] at E
    apply E.congr;intro s;exact (field_restore q W s).symm
  have V:Tendsto (fun s=>(W s).2) (𝓝[>] (0:ℝ)) (𝓝 Jb):=by
    have E:=A.mul J;simp only [one_mul] at E
    apply E.congr;intro s;exact (momentum_restore q W s).symm
  have C:Tendsto (fun s=>conj (W s).1) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_conj.continuousAt.tendsto.comp U)
  simpa only [workC,zero_mul] using C.mul V
theorem physical_uv_longitudinal {q:ℂ}{W:ℝ→UP}{Fb:ℂ}
    (F:Tendsto (EFfield q W) (𝓝[>] (0:ℝ)) (𝓝 Fb))
    (J:Tendsto (chargeSource q W) (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have A:=clock_uv (-q)
  have J0:Tendsto (EFcanon q W) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have N:=J.neg;simp only [neg_zero] at N
    apply N.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with s sp hs
    unfold chargeSource EFcanon
    rw [actual_charge_source_from_EF W ⟨sp,hs⟩];ring
  have U:Tendsto (fun s=>(W s).1) (𝓝[>] (0:ℝ)) (𝓝 Fb):=by
    have E:=A.mul F;simp only [one_mul] at E
    apply E.congr;intro s;exact (field_restore q W s).symm
  have V:Tendsto (fun s=>(W s).2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have E:=A.mul J0;simp only [mul_zero] at E
    apply E.congr;intro s;exact (momentum_restore q W s).symm
  have C:Tendsto (fun s=>conj (W s).1) (𝓝[>] (0:ℝ)) (𝓝 (conj Fb)):=
    Complex.continuous_conj.continuousAt.tendsto.comp U
  simpa only [workC,mul_zero] using C.mul V
def SourceFree(L:Bool)(q:ℂ)(W:ℝ→UP):Prop:=
    if L then ∃Fb:ℂ,Tendsto (EFfield q W) (𝓝[>] (0:ℝ)) (𝓝 Fb)∧
       Tendsto (chargeSource q W) (𝓝[>] (0:ℝ)) (𝓝 0)
    else ∃Jb:ℂ,Tendsto (EFfield q W) (𝓝[>] (0:ℝ)) (𝓝 0)∧
       Tendsto (EFcanon q W) (𝓝[>] (0:ℝ)) (𝓝 Jb)
theorem physical_sourcefree_work {L:Bool}{q:ℂ}{W:ℝ→UP}(U:SourceFree L q W):
    Tendsto (fun s=>workC (W s)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  cases L
  · obtain ⟨Jb,F,J⟩:=U;exact physical_uv_transverse F J
  · obtain ⟨Fb,F,J⟩:=U;exact physical_uv_longitudinal F J
theorem no_physical_growth {L:Bool}{q:ℂ}(hq:0<q.re){k:ℝ}{W:ℝ→UP}(D:Solves L q k W)
    (U:SourceFree L q W){Fh Dh:ℂ}
    (F:Tendsto (EFfield q W) (𝓝[<] (1:ℝ)) (𝓝 Fh))
    (J:Tendsto (EFderiv L q W) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    ∀s∈exterior,W s=0:=
  actual_no_growing hq D (physical_sourcefree_work U) (physical_UHP_horizon hq F J)

theorem clock_phase_sq {q:ℂ}(hq:q.re=0)(s:ℝ):
    conj (clock (-q) s)*clock (-q) s=1:=by
  have H:‖clock (-q) s‖=1:=by
    simp [clock,Complex.norm_exp,Complex.mul_re,hq]
  rw [General.conj_sq]
  have E:Euclidean.absSq (clock (-q) s)=Complex.normSq (clock (-q) s):=by
    unfold Euclidean.absSq;rw [Complex.normSq_apply];ring
  rw [E,Complex.normSq_eq_norm_sq,H];norm_num
theorem actual_real_work {L:Bool}{q:ℂ}(hq:q.re=0)(W:ℝ→UP){s:ℝ}(hs:s∈exterior):
    workC (W s)=conj (EFfield q W s)*EFbalance L q W s:=by
  unfold workC
  rw [field_restore q W s,balance_restore L q W hs,map_mul]
  calc _=(conj (clock (-q) s)*clock (-q) s)*(conj (EFfield q W s)*EFbalance L q W s):=by ring
    _=_:=by rw [clock_phase_sq hq,one_mul]
theorem physical_real_horizon {L:Bool}{q:ℂ}(hq:q.re=0){W:ℝ→UP}{Fh Dh:ℂ}
    (F:Tendsto (EFfield q W) (𝓝[<] (1:ℝ)) (𝓝 Fh))
    (D:Tendsto (EFderiv L q W) (𝓝[<] (1:ℝ)) (𝓝 Dh)):
    Tendsto (fun s=>workC (W s)) (𝓝[<] (1:ℝ)) (𝓝 (-q*(Euclidean.absSq Fh:ℂ))):=by
  have C:Tendsto (fun s=>conj (EFfield q W s)) (𝓝[<] (1:ℝ)) (𝓝 (conj Fh)):=
    Complex.continuous_conj.continuousAt.tendsto.comp F
  have E:=C.mul (balance_limit F D)
  have H:conj Fh*(-q*Fh)= -q*(Euclidean.absSq Fh:ℂ):=by
    rw [←General.conj_sq Fh];ring
  rw [H] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with s hs sp
  exact (actual_real_work hq W ⟨sp,hs⟩).symm
theorem physical_real_flux {L:Bool}{q:ℂ}(hq:q.re=0){k:ℝ}{W:ℝ→UP}(Sol:Solves L q k W)
    {Fh Dh:ℂ}(F:Tendsto (EFfield q W) (𝓝[<] (1:ℝ)) (𝓝 Fh))
    (D:Tendsto (EFderiv L q W) (𝓝[<] (1:ℝ)) (𝓝 Dh))
    {s:ℝ}(hs:s∈exterior):
    (workC (W s)).im= -q.im*Euclidean.absSq Fh:=by
  have A:=Complex.continuous_im.continuousAt.tendsto.comp (physical_real_horizon hq F D)
  have E:(-q*(Euclidean.absSq Fh:ℂ)).im= -q.im*Euclidean.absSq Fh:=by simp [Complex.mul_im]
  rw [E] at A
  have B:Tendsto (fun t=>(workC (W t)).im) (𝓝[<] (1:ℝ)) (𝓝 ((workC (W s)).im)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with t ht tp
    exact actual_real_flux_constant hq Sol hs ⟨tp,ht⟩
  exact tendsto_nhds_unique B A
theorem no_physical_real_sourcefree {L:Bool}{q:ℂ}(hq:q.re=0)(hn:q.im≠0){k:ℝ}
    {W:ℝ→UP}(Sol:Solves L q k W)(U:SourceFree L q W)
    {Fh Dh:ℂ}(Fh0:Fh≠0)(F:Tendsto (EFfield q W) (𝓝[<] (1:ℝ)) (𝓝 Fh))
    (D:Tendsto (EFderiv L q W) (𝓝[<] (1:ℝ)) (𝓝 Dh)) : False:=by
  have A:Tendsto (fun s=>(workC (W s)).im) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_im.continuousAt.tendsto.comp (physical_sourcefree_work U))
  have B:Tendsto (fun s=>(workC (W s)).im) (𝓝[>] (0:ℝ)) (𝓝 (-q.im*Euclidean.absSq Fh)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with s sp hs
    exact (physical_real_flux hq Sol F D (s:=s) ⟨sp,hs⟩).symm
  have E:=tendsto_nhds_unique B A
  exact Fh0 (Euclidean.absSq_eq_zero ((mul_eq_zero.mp E).resolve_left (neg_ne_zero.mpr hn)))
#print axioms no_physical_growth
#print axioms physical_real_flux
#print axioms no_physical_real_sourcefree
end AdS5CFT4.Gauge.MaxwellStatic
