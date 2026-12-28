import AdS5CFT4.Gauge.NeutralScalarBoundary
/-! Physical scalar mode exclusion on the whole exterior. No
integral norm assumption is needed: actual local renormalized
work has a signed derivative, and the two physical endpoint
limits force it to vanish identically. This is mode stability
of the selected minimally coupled scalar channel, not a proof
of all nonlinear black-D3 perturbations. -/
noncomputable section
namespace AdS5CFT4.Gauge.NeutralScalar
open Real Complex Set Filter
open scoped Topology
theorem actual_reWork {μ k r:ℝ}{q:ℂ}(M:Mode μ k q)(hr:1<r):
    HasDerivAt (fun r=>(work M r).re)
      (energy μ k r (M.u r) (M.p r/(P r:ℂ))+(q.re^2-q.im^2)*W r*Complex.normSq (M.u r)) r:=by
  apply (reCLM.hasFDerivAt.comp_hasDerivAt r (actual_work_jet M hr)).congr_deriv
  simp [Complex.mul_re,Complex.mul_im,pow_two]
theorem actual_imWork {μ k r:ℝ}{q:ℂ}(M:Mode μ k q)(hr:1<r):
    HasDerivAt (fun r=>(work M r).im)
      (2*q.re*q.im*W r*Complex.normSq (M.u r)) r:=by
  apply (imCLM.hasFDerivAt.comp_hasDerivAt r (actual_work_jet M hr)).congr_deriv
  simp [Complex.mul_re,Complex.mul_im,pow_two]
  ring_nf
  simp
private theorem both_ends_zero {f d:ℝ→ℝ}
    (D:∀r,1<r→HasDerivAt f (d r) r)(N:∀r,1<r→0≤d r)
    (A:Tendsto f (𝓝[>] (1:ℝ)) (𝓝 0))(B:Tendsto f atTop (𝓝 0)):
    ∀r,1<r→d r=0:=by
  have M:MonotoneOn f (Ioi (1:ℝ)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (1:ℝ))
    · intro r hr;exact (D r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [isOpen_Ioi.interior_eq] at hr
      exact (D r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [isOpen_Ioi.interior_eq] at hr
      rw [(D r hr).deriv]
      exact N r hr
  have E(r:ℝ)(hr:1<r):f r=0:=by
    have H:∀ᶠ y in 𝓝[>] (1:ℝ),f y≤f r:=by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds hr)] with y hy yr
      exact M hy hr yr.le
    have P:∀ᶠ y:ℝ in atTop,f r≤f y:=by
      filter_upwards [eventually_ge_atTop r] with y hy
      exact M hr (hr.trans_le hy) hy
    exact le_antisymm (ge_of_tendsto B P) (le_of_tendsto A H)
  intro r hr
  have H:f=ᶠ[𝓝 r] (fun _=>0):=by filter_upwards [Ioi_mem_nhds hr] with y hy;exact E y hy
  have J:=(D r hr).congr_of_eventuallyEq H.symm
  simpa using J.deriv.symm
theorem no_growing_mode {μ k:ℝ}{q:ℂ}(hm:-4≤μ)(hq:0<q.re)(M:Mode μ k q)
    (inH:Incoming M){A:ℂ}
    (U:Tendsto (uvScaled M) atTop (𝓝 A))
    (D:Tendsto (fun r:ℝ=>(r:ℂ)*uvDeriv M r) atTop (𝓝 0)):
    ∀r,1<r→M.u r=0:=by
  have H:=physical_growing_horizon inH hq
  have B:=physical_uv M U D
  by_cases Q:q.im=0
  · have E(r:ℝ)(hr:1<r):HasDerivAt (fun t=>(work M t).re)
        (energy μ k r (M.u r) (M.p r/(P r:ℂ))+q.re^2*W r*Complex.normSq (M.u r)) r:=by
      simpa [Q] using actual_reWork M hr
    have N(r:ℝ)(hr:1<r):
        0≤energy μ k r (M.u r) (M.p r/(P r:ℂ))+q.re^2*W r*Complex.normSq (M.u r):=
      add_nonneg (energy_nonnegative hm hr _ _) (mul_nonneg (mul_nonneg (sq_nonneg _) (W_pos hr).le) (Complex.normSq_nonneg _))
    have F:=both_ends_zero E N
      (by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp H)
      (by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp B)
    intro r hr
    by_contra V
    have P:=energy_positive (k:=k) hm hr V (M.p r/(P r:ℂ))
    have J:=mul_nonneg (mul_nonneg (sq_nonneg q.re) (W_pos hr).le) (Complex.normSq_nonneg (M.u r))
    linarith [F r hr]
  · have E(r:ℝ)(hr:1<r):HasDerivAt (fun t=>q.im*(work M t).im)
        (2*q.re*q.im^2*W r*Complex.normSq (M.u r)) r:=by
      apply ((actual_imWork M hr).const_mul q.im).congr_deriv
      ring
    have N(r:ℝ)(hr:1<r):0≤2*q.re*q.im^2*W r*Complex.normSq (M.u r):=
      mul_nonneg (by positivity [W_pos hr]) (Complex.normSq_nonneg _)
    have F:=both_ends_zero E N
      (by simpa [Function.comp_def] using (Complex.continuous_im.continuousAt.tendsto.comp H).const_mul q.im)
      (by simpa [Function.comp_def] using (Complex.continuous_im.continuousAt.tendsto.comp B).const_mul q.im)
    intro r hr
    by_contra V
    have P:0<2*q.re*q.im^2*W r*Complex.normSq (M.u r):=
      mul_pos (by positivity [W_pos hr,sq_pos_of_ne_zero Q]) (Complex.normSq_pos.mpr V)
    linarith [F r hr]
theorem no_real_nonzero_incoming {μ k:ℝ}{q:ℂ}(hq:q.re=0)(hω:q.im≠0)(M:Mode μ k q)
    (inH:Incoming M)(hn:inH.H≠0){A:ℂ}
    (U:Tendsto (uvScaled M) atTop (𝓝 A))
    (D:Tendsto (fun r:ℝ=>(r:ℂ)*uvDeriv M r) atTop (𝓝 0)):False:=by
  have E(r:ℝ)(hr:1<r):HasDerivAt (fun t=>(work M t).im) 0 r:=by simpa [hq] using actual_imWork M hr
  have F:DifferentiableOn ℝ (fun t=>(work M t).im) (Ioi (1:ℝ)):=fun t ht=>(E t ht).differentiableAt.differentiableWithinAt
  obtain ⟨c,C⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (1:ℝ)).isPreconnected F
    (fun t ht=>(E t ht).deriv)
  have B:=Complex.continuous_im.continuousAt.tendsto.comp (physical_uv M U D)
  have CT:Tendsto (fun t=>(work M t).im) atTop (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    exact (C r hr).symm
  have c0:c=0:=tendsto_nhds_unique CT (by simpa [Function.comp_def] using B)
  have CH:Tendsto (fun t=>(work M t).im) (𝓝[>] (1:ℝ)) (𝓝 c):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ))] with r hr
    exact (C r hr).symm
  have A:=Complex.continuous_im.continuousAt.tendsto.comp (physical_real_horizon inH hq)
  have K:c=q.im*Complex.normSq inH.H:=tendsto_nhds_unique CH (by simpa [Function.comp_def,Complex.mul_im] using A)
  rw [c0] at K
  exact (mul_ne_zero hω (Complex.normSq_pos.mpr hn).ne') K.symm
theorem no_static_mode {μ k:ℝ}(hm:-4≤μ)(M:Mode μ k 0)
    (inH:Incoming M){A:ℂ}
    (U:Tendsto (uvScaled M) atTop (𝓝 A))
    (D:Tendsto (fun r:ℝ=>(r:ℂ)*uvDeriv M r) atTop (𝓝 0)):
    ∀r,1<r→M.u r=0:=by
  have H:Tendsto (work M) (𝓝[>] (1:ℝ)) (𝓝 0):=by
    simpa using physical_real_horizon inH (by simp)
  have B:=physical_uv M U D
  have E(r:ℝ)(hr:1<r):HasDerivAt (fun t=>(work M t).re)
      (energy μ k r (M.u r) (M.p r/(P r:ℂ))) r:=by
    simpa using actual_reWork M hr
  have F:=both_ends_zero E (fun r hr=>energy_nonnegative hm hr _ _)
    (by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp H)
    (by simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp B)
  intro r hr
  by_contra V
  exact (energy_positive hm hr V _).ne' (F r hr)
#print axioms no_static_mode
#print axioms no_growing_mode
#print axioms no_real_nonzero_incoming
end AdS5CFT4.Gauge.NeutralScalar
