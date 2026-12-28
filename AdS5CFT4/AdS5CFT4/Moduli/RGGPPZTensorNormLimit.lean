import AdS5CFT4.Moduli.RGGPPZTensorInnerProduct
/-! Genuine two-ended physical radial improper inner product:
IR cutoff a↓0 and UV b→∞ independently, without assuming
the norm integral converges. The pulled-back polynomial weight
is regular and gives the actual limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
open Real Set Filter MeasureTheory
open scoped Topology Interval
theorem gap_IR(L:ℝ):Tendsto (gap L) (𝓝[>] 0) (𝓝 0):=by
  have c:Continuous (gap L):=by unfold gap Z;fun_prop
  have h:Tendsto (gap L) (𝓝 0) (𝓝 (gap L 0)):=c.continuousAt.tendsto
  simpa [gap,Z] using h.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem gap_UV {L:ℝ}(lp:0<L):Tendsto (gap L) atTop (𝓝 1):=by
  unfold gap;simpa using tendsto_const_nhds.sub ((z_UV lp).pow 2)
theorem actual_inner_limit {L:ℝ}(lp:0<L)(n m:ℕ):
    Tendsto (fun z:ℝ×ℝ=>∫u in z.1..z.2,exp (2*warp L u)*radial n L u*radial m L u)
      ((𝓝[>] (0:ℝ))×ˢ atTop)
      (𝓝 (∫v in (0:ℝ)..1,L/2*weight v*(p n).eval v*(p m).eval v)):=by
  let f:=fun v=>L/2*weight v*(p n).eval v*(p m).eval v
  let P:=fun v:ℝ=>∫x in (0:ℝ)..v,f x
  have fc:Continuous f:=by unfold f weight;fun_prop
  have Pc:Continuous P:=continuous_iff_continuousAt.2 (fun v=>(fc.integral_hasStrictDerivAt 0 v).hasDerivAt.continuousAt)
  have A: Tendsto (fun z:ℝ×ℝ=>P (gap L z.1)) ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 (P 0)):=
    ((Pc.continuousAt.tendsto.comp (gap_IR L))).comp tendsto_fst
  have B:Tendsto (fun z:ℝ×ℝ=>P (gap L z.2)) ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 (P 1)):=
    ((Pc.continuousAt.tendsto.comp (gap_UV lp))).comp tendsto_snd
  have e:=B.sub A
  have p0:P 0=0:=by unfold P;simp
  rw [p0,sub_zero] at e
  apply e.congr'
  have tf:Tendsto (fun z:ℝ×ℝ=>z.1) ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝[>] (0:ℝ)):=tendsto_fst
  have ts:Tendsto (fun z:ℝ×ℝ=>z.2) ((𝓝[>] (0:ℝ))×ˢ atTop) atTop:=tendsto_snd
  have aPos:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),0<z.1:=tf.eventually self_mem_nhdsWithin
  have aLt:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),z.1<1:=
    tf.eventually ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have bGt:∀ᶠ z:ℝ×ℝ in ((𝓝[>] (0:ℝ))×ˢ atTop),1<z.2:=ts.eventually (eventually_gt_atTop 1)
  filter_upwards [aPos,aLt,bGt] with z ap a1 b1
  rw [cutoff_inner lp ap (by linarith : z.1≤z.2)]
  unfold P
  change (∫x in 0..gap L z.2,f x)-(∫x in 0..gap L z.1,f x) = ∫x in gap L z.1..gap L z.2,f x
  have i:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (fc.intervalIntegrable (0:ℝ) (gap L z.1))
    (fc.intervalIntegrable (gap L z.1) (gap L z.2))
  linarith only [i]
theorem true_normalizable {L:ℝ}(lp:0<L)(n:ℕ):
    Tendsto (fun z:ℝ×ℝ=>∫u in z.1..z.2,exp (2*warp L u)*radial n L u^2)
      ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 (∫v in (0:ℝ)..1,normDensity n L v)) ∧
      0<∫v in (0:ℝ)..1,normDensity n L v:=by
  have e:=actual_inner_limit lp n n
  have a(u:ℝ):exp (2*warp L u)*radial n L u*radial n L u=exp (2*warp L u)*radial n L u^2:=by ring
  have b(v:ℝ):L/2*weight v*(p n).eval v*(p n).eval v=normDensity n L v:=by unfold normDensity weight;ring
  simp_rw [a,b] at e
  exact ⟨e,norm_positive lp n⟩
theorem true_orthogonal {L:ℝ}(lp:0<L){n m:ℕ}(ne:n≠m):
    Tendsto (fun z:ℝ×ℝ=>∫u in z.1..z.2,exp (2*warp L u)*radial n L u*radial m L u)
      ((𝓝[>] (0:ℝ))×ˢ atTop) (𝓝 0):=by
  have e:=actual_inner_limit lp n m
  have eq(v:ℝ):L/2*weight v*(p n).eval v*(p m).eval v=(L/2)*(weight v*(p n).eval v*(p m).eval v):=by ring
  simp_rw [eq,intervalIntegral.integral_const_mul,orthogonality ne,mul_zero] at e
  exact e
#print axioms actual_inner_limit
#print axioms true_normalizable
#print axioms true_orthogonal
end AdS5CFT4.Moduli.RGWall.GPPZ.Tensor
