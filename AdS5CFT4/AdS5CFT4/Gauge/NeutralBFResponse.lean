import AdS5CFT4.Gauge.NeutralScalarStability
/-! The BF-saturated neutral 20′ scalar with a true logarithmic
source. Its conserved Lorentzian work is finite in imaginary
part even though the unrenormalized real work may diverge. -/
noncomputable section
namespace AdS5CFT4.Gauge.NeutralScalar
open Real Complex Filter Set
open scoped Topology ComplexConjugate
def bfFinite{μ k:ℝ}{q:ℂ}(M:Mode μ k q)(A:ℂ)(r:ℝ):ℂ:=
  uvScaled M r-A*(Real.log r:ℂ)
def bfLogError{μ k:ℝ}{q:ℂ}(M:Mode μ k q)(A:ℂ)(r:ℝ):ℂ:=
  (Real.log r:ℂ)*((r:ℂ)*uvDeriv M r-A)
private theorem logWork_identity(A Y D:ℂ)(l c:ℝ):
    (conj Y*(c:ℂ)*D).im=c*((conj (Y-A*(l:ℂ))*D+conj A*((l:ℂ)*(D-A))).im):=by
  simp [Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.sub_re,Complex.conj_im,Complex.conj_re,
    Complex.add_im,Complex.add_re]
  ring
theorem actual_bf_uv_im {μ k:ℝ}{q:ℂ}(M:Mode μ k q)(A:ℂ){r:ℝ}(hr:1<r):
    (work M r).im=(1-1/r^4)*(conj (bfFinite M A r)*((r:ℂ)*uvDeriv M r)+
        conj A*bfLogError M A r).im:=by
  rw [actual_uv_work M hr]
  rw [show (1-1/(r:ℂ)^4)=((1-1/r^4:ℝ):ℂ) by push_cast;rfl]
  unfold bfFinite bfLogError
  simpa only [mul_assoc] using logWork_identity A (uvScaled M r) ((r:ℂ)*uvDeriv M r) (Real.log r) (1-1/r^4)
/-- Physical BF data: Y=A ln r+B+o(1), rY′→A, with the
logarithm-enhanced error tending to zero. This last condition
is a separate regularity hypothesis, not differentiation of o(1). -/
theorem bf_uv_flux_limit {μ k:ℝ}{q:ℂ}(M:Mode μ k q){A B:ℂ}
    (U:Tendsto (bfFinite M A) atTop (𝓝 B))
    (V:Tendsto (fun r:ℝ=>(r:ℂ)*uvDeriv M r) atTop (𝓝 A))
    (D:Tendsto (bfLogError M A) atTop (𝓝 0)):
    Tendsto (fun r=>(work M r).im) atTop (𝓝 (conj B*A).im):=by
  have R:Tendsto (fun r:ℝ=>1-1/r^4) atTop (𝓝 1):=by
    have J:=(tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4
    have K:=J.const_sub 1
    simpa [div_eq_mul_inv,inv_pow] using K
  have C:=Complex.continuous_conj.continuousAt.tendsto.comp U
  have S:=(C.mul V).add (D.const_mul (conj A))
  simp only [mul_zero,add_zero] at S
  have E:=Complex.continuous_im.continuousAt.tendsto.comp S
  have H:=R.mul E
  simp only [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  exact (actual_bf_uv_im M A hr).symm
theorem true_constant_flux {μ k:ℝ}{q:ℂ}(M:Mode μ k q)(hq:q.re=0)(Ih:Incoming M):
    ∀r,1<r→(work M r).im=q.im*Complex.normSq Ih.H:=by
  have E(r:ℝ)(hr:1<r):HasDerivAt (fun t=>(work M t).im) 0 r:=by
    simpa [hq] using actual_imWork M hr
  have F:DifferentiableOn ℝ (fun t=>(work M t).im) (Ioi (1:ℝ)):=
    fun t ht=>(E t ht).differentiableAt.differentiableWithinAt
  obtain ⟨c,C⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (1:ℝ)).isPreconnected F
    (fun t ht=>(E t ht).deriv)
  have CH:Tendsto (fun t=>(work M t).im) (𝓝[>] (1:ℝ)) (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ))] with r hr
    exact (C r hr).symm
  have H:=Complex.continuous_im.continuousAt.tendsto.comp (physical_real_horizon Ih hq)
  have K:c=q.im*Complex.normSq Ih.H:=
    tendsto_nhds_unique CH (by simpa [Function.comp_def,Complex.mul_im] using H)
  intro r hr
  exact (C r hr).trans K
theorem actual_bf_absorption {μ k:ℝ}{q:ℂ}(M:Mode μ k q)(hq:q.re=0)(Ih:Incoming M){A B:ℂ}
    (U:Tendsto (bfFinite M A) atTop (𝓝 B))
    (V:Tendsto (fun r:ℝ=>(r:ℂ)*uvDeriv M r) atTop (𝓝 A))
    (D:Tendsto (bfLogError M A) atTop (𝓝 0)):
    (conj B*A).im=q.im*Complex.normSq Ih.H:=by
  have H:Tendsto (fun t=>(work M t).im) atTop (𝓝 (q.im*Complex.normSq Ih.H)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    exact (true_constant_flux M hq Ih r hr).symm
  exact tendsto_nhds_unique (bf_uv_flux_limit M U V D) H
#print axioms actual_bf_uv_im
#print axioms actual_bf_absorption
end AdS5CFT4.Gauge.NeutralScalar
