import AdS5CFT4.Gauge.NeutralScalarEnergy
/-! Physical incoming clock and source-free BF-corrected work:
regular EF value and first radial derivative suffice at horizon,
and log-free normalizable UV value Y=r²φ with rY′→0 suffices
at infinity. Actual clock is the independently verified five-
dimensional tortoise, not an arbitrary exponential weight. -/
noncomputable section
namespace AdS5CFT4.Gauge.NeutralScalar
open Real Complex Filter Set
open scoped Topology ComplexConjugate
open AdS5CFT4.Gauge.Chaos (tortoise tortoise_deriv)
def clock(q:ℂ)(r:ℝ):ℂ:=exp (q*(tortoise r:ℂ))
theorem clock_jet {q:ℂ}{r:ℝ}(hr:1<r):HasDerivAt (clock q) (clock q r*q/(F r:ℂ)) r:=by
  have D:=((tortoise_deriv hr).ofReal_comp.const_mul q).cexp
  apply D.congr_deriv
  change _=_
  unfold clock
  have E:AdS5CFT4.Gauge.Chaos.modF r=F r:=by unfold AdS5CFT4.Gauge.Chaos.modF AdS5CFT4.Moduli.Black.lapse F;ring
  rw [E]
  push_cast
  ring
theorem tortoise_horizon:Tendsto tortoise (𝓝[>] (1:ℝ)) atBot:=by
  have C:ContinuousAt (fun r:ℝ=>(r-1)/(r+1)) 1:=by
    fun_prop (disch := norm_num)
  have E:Tendsto (fun r:ℝ=>(r-1)/(r+1)) (𝓝[>] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ))] with r hr
      have R:1<r:=hr
      exact div_pos (sub_pos.mpr R) (show (0:ℝ)<r+1 by linarith)
  have J:=(Real.tendsto_log_nhdsGT_zero.comp E).atBot_div_const (by norm_num:0<(4:ℝ))
  have K:Tendsto (fun r:ℝ=>Real.arctan r/2) (𝓝[>] (1:ℝ)) (𝓝 (Real.arctan 1/2)):=
    ((Real.continuous_arctan.div_const 2).continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact J.atBot_add K
theorem clock_normSq(q:ℂ)(r:ℝ):Complex.normSq (clock q r)=Real.exp (2*q.re*tortoise r):=by
  rw [Complex.normSq_eq_norm_sq]
  unfold clock
  rw [Complex.norm_exp,←Real.exp_natCast_mul]
  simp [Complex.mul_re]
  ring
theorem horizon_decay {q:ℂ}(hq:0<q.re):Tendsto (fun r=>Complex.normSq (clock q r)) (𝓝[>] (1:ℝ)) (𝓝 0):=by
  have E:=Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by positivity:0<2*q.re)).mpr tortoise_horizon)
  apply E.congr
  intro r
  exact (clock_normSq q r).symm
theorem horizon_unit {q:ℂ}(hq:q.re=0)(r:ℝ):Complex.normSq (clock q r)=1:=by rw [clock_normSq,hq];norm_num
structure Incoming {μ k:ℝ}{q:ℂ}(M:Mode μ k q) where
  U : ℝ→ℂ
  V : ℝ→ℂ
  H : ℂ
  D : ℂ
  Du : ∀r:ℝ,1<r→HasDerivAt U (V r) r
  restore : ∀r,1<r→M.u r=clock q r*U r
  value : Tendsto U (𝓝[>] (1:ℝ)) (𝓝 H)
  slopeLim : Tendsto V (𝓝[>] (1:ℝ)) (𝓝 D)
theorem restore_momentum {μ k:ℝ}{q:ℂ}{M:Mode μ k q}(E:Incoming M){r:ℝ}(hr:1<r):
    M.p r=clock q r*(q*(r:ℂ)^3*E.U r+(P r:ℂ)*E.V r):=by
  have D:HasDerivAt M.u (clock q r*q/(F r:ℂ)*E.U r+clock q r*E.V r) r:=by
    have A: M.u=ᶠ[𝓝 r] (fun t=>clock q t*E.U t):=by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact E.restore t ht
    have P0:HasDerivAt (fun t=>clock q t*E.U t) _ r:=(clock_jet hr).mul (E.Du r hr)
    exact P0.congr_of_eventuallyEq A
  have J:=(M.Du r hr).deriv.symm.trans D.deriv
  have F0:(F r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (F_positive hr).ne'
  have P0:(P r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (P_pos hr).ne'
  apply (div_left_inj' P0).1
  rw [J]
  unfold P
  push_cast
  field_simp [F0,show (r:ℂ)≠0 from Complex.ofReal_ne_zero.mpr (by linarith)] <;>ring
def incomingWork{μ k:ℝ}{q:ℂ}{M:Mode μ k q}(E:Incoming M)(r:ℝ):ℂ:=
  conj (E.U r)*(q*(r:ℂ)^3*E.U r+(P r:ℂ)*E.V r+((2*(r^4-1):ℝ):ℂ)*E.U r)
theorem actual_work_restore {μ k:ℝ}{q:ℂ}{M:Mode μ k q}(E:Incoming M){r:ℝ}(hr:1<r):
    work M r=(Complex.normSq (clock q r):ℂ)*incomingWork E r:=by
  unfold work renormMomentum incomingWork
  rw [E.restore r hr,restore_momentum E hr]
  generalize clock q r=c
  generalize E.U r=u
  generalize E.V r=v
  have D:conj c*c=(Complex.normSq c:ℂ):=by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring
  rw [show conj (c*u)=conj c*conj u by simp]
  linear_combination (conj u*(q*(r:ℂ)^3*u+(P r:ℂ)*v+((2*(r^4-1):ℝ):ℂ)*u))*D
theorem incoming_work_limit {μ k:ℝ}{q:ℂ}{M:Mode μ k q}(E:Incoming M):
    Tendsto (incomingWork E) (𝓝[>] (1:ℝ)) (𝓝 (q*(Complex.normSq E.H:ℂ))):=by
  have R:Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 (1:ℂ)):=by
    simpa using Complex.continuous_ofReal.continuousAt (x:=(1:ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  have Pf:ContinuousAt P 1:=by unfold P F;fun_prop (disch := norm_num)
  have P0:P 1=0:=by norm_num [P,F]
  have J:Tendsto (fun r:ℝ=>(P r:ℂ)) (𝓝[>] (1:ℝ)) (𝓝 0):=by
    have S:=Complex.continuous_ofReal.continuousAt.tendsto.comp (Pf.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ))))
    simpa [P0,Function.comp_def] using S
  have K:Tendsto (fun r:ℝ=>((2*(r^4-1):ℝ):ℂ)) (𝓝[>] (1:ℝ)) (𝓝 0):=by
    simpa using (((R.pow 4).sub_const 1).const_mul 2)
  have C:=Complex.continuous_conj.continuousAt.tendsto.comp E.value
  have S:=C.mul ((((R.pow 3).const_mul q).mul E.value).add (J.mul E.slopeLim) |>.add (K.mul E.value))
  have A:conj E.H*(q*1^3*E.H+0*E.D+0*E.H)=q*(Complex.normSq E.H:ℂ):=by
    have Z:conj E.H*E.H=(Complex.normSq E.H:ℂ):=by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;>ring
    calc
      _=q*(conj E.H*E.H):=by ring
      _=_:=by rw [Z]
  rw [A] at S
  apply S.congr
  intro r
  unfold incomingWork
  simp
theorem physical_growing_horizon {μ k:ℝ}{q:ℂ}{M:Mode μ k q}(E:Incoming M)(hq:0<q.re):
    Tendsto (work M) (𝓝[>] (1:ℝ)) (𝓝 0):=by
  have A:=Complex.continuous_ofReal.continuousAt.tendsto.comp (horizon_decay hq)
  have B:=A.mul (incoming_work_limit E)
  simp only [Complex.ofReal_zero,zero_mul] at B
  apply B.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ))] with r hr
  exact (actual_work_restore E hr).symm
theorem physical_real_horizon {μ k:ℝ}{q:ℂ}{M:Mode μ k q}(E:Incoming M)(hq:q.re=0):
    Tendsto (work M) (𝓝[>] (1:ℝ)) (𝓝 (q*(Complex.normSq E.H:ℂ))):=by
  apply (incoming_work_limit E).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ))] with r hr
  rw [actual_work_restore E hr,horizon_unit hq,Complex.ofReal_one,one_mul]
def uvScaled{μ k:ℝ}{q:ℂ}(M:Mode μ k q)(r:ℝ):ℂ:=(r:ℂ)^2*M.u r
def uvDeriv{μ k:ℝ}{q:ℂ}(M:Mode μ k q)(r:ℝ):ℂ:=2*(r:ℂ)*M.u r+(r:ℂ)^2*(M.p r/(P r:ℂ))
theorem actual_uv_jet {μ k:ℝ}{q:ℂ}(M:Mode μ k q){r:ℝ}(hr:1<r):
    HasDerivAt (uvScaled M) (uvDeriv M r) r:=by
  have R:HasDerivAt (fun r:ℝ=>(r:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  apply ((R.pow 2).mul (M.Du r hr)).congr_deriv
  simp [uvDeriv]
theorem actual_uv_work {μ k:ℝ}{q:ℂ}(M:Mode μ k q){r:ℝ}(hr:1<r):
    work M r=conj (uvScaled M r)*((1-1/(r:ℂ)^4)*((r:ℂ)*uvDeriv M r)):=by
  have R:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (by linarith)
  unfold work uvScaled uvDeriv renormMomentum
  have P0:(P r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (P_pos hr).ne'
  rw [map_mul,map_pow,Complex.conj_ofReal]
  unfold P F
  push_cast at *
  have Q:(r:ℂ)^4-1≠0:=by
    rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub]
    apply Complex.ofReal_ne_zero.mpr
    nlinarith [pow_lt_pow_left₀ hr (by norm_num:0≤(1:ℝ)) (by norm_num:4≠0)]
  field_simp [R,P0,Q] <;>ring
theorem physical_uv {μ k:ℝ}{q:ℂ}(M:Mode μ k q){A:ℂ}
    (U:Tendsto (uvScaled M) atTop (𝓝 A))
    (D:Tendsto (fun r:ℝ=>(r:ℂ)*uvDeriv M r) atTop (𝓝 0)):
    Tendsto (work M) atTop (𝓝 0):=by
  have C:=Complex.continuous_conj.continuousAt.tendsto.comp U
  have I:Tendsto (fun r:ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
    have E:=Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
    simpa [Function.comp_def,Complex.ofReal_inv] using E
  have J:= (I.pow 4).const_sub 1
  norm_num at J
  have B:=C.mul (J.mul D)
  simp only [mul_zero] at B
  apply B.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  rw [actual_uv_work M hr]
  simp [div_eq_mul_inv,inv_pow]
#print axioms physical_growing_horizon
#print axioms physical_real_horizon
#print axioms physical_uv
end AdS5CFT4.Gauge.NeutralScalar
