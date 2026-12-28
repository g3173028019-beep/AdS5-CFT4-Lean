import AdS5CFT4.Gauge.ChaosStarOnShell
/-! # Nondegenerate transfer from UV response to regular horizon data
The Wronskian of source/normalizable waves is *actually transported*
through the exterior. Its value divided by u is 2n(0), including at
the true horizon. This removes a possible accidental proportionality
between two pole-skipping directions. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Complex Real Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped Topology
def wr (u:ℝ):=wave 1 0 u*waveD 0 1 u-wave 0 1 u*waveD 1 0 u
def wrRat (u:ℝ):=wr u/(u:ℂ)
theorem wr_cont:Continuous wr:=((wave_con 1 0).mul (waveD_con 0 1)).sub ((wave_con 0 1).mul (waveD_con 1 0))
theorem wr_deriv {u:ℝ} (p:u∈Ioo (0:ℝ) 1):HasDerivAt wrRat 0 u:=by
  have h:=(((wD 1 0 p.1).mul (wDD 0 1 p)).sub ((wD 0 1 p.1).mul (wDD 1 0 p)))
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  have n:(u:ℂ)≠0:=ofReal_ne_zero.mpr p.1.ne'
  apply (h.div U n).congr_deriv
  have A:=wave_reduced 0 1 (show u∈Ioc (0:ℝ) 1 from ⟨p.1,p.2.le⟩)
  have B:=wave_reduced 1 0 (show u∈Ioc (0:ℝ) 1 from ⟨p.1,p.2.le⟩)
  unfold eqn at A B;simp only [Pi.sub_apply,Pi.mul_apply];field_simp [n]
  linear_combination -(wave 1 0 u)*A+(wave 0 1 u)*B
theorem wr_uv:Tendsto wrRat (𝓝[>] 0) (𝓝 (2*profile zero)):=by
  have T:ContinuousAt (soln 0 1) (0:ℝ):=(soln_d _ _ _).continuousAt
  have x0:((zero:AdS5CFT4.Gauge.ShearVolterra.Seg):ℝ)=0:=rfl
  have NT: soln 0 1 0=profile zero:=by simpa only [normalized_sol,x0] using agrees 0 1 zero
  let F:=fun u:ℝ=> wave 1 0 u*(2*soln 0 1 u+(u:ℂ)*extn (slope 0 1) u)-
    ((u:ℂ)*soln 0 1 u)*waveD 1 0 u
  have FC:ContinuousAt F 0:=( (wave_con 1 0).continuousAt.mul ((continuousAt_const.mul T).add (Complex.continuous_ofReal.continuousAt.mul (ext_cont _).continuousAt))).sub ((Complex.continuous_ofReal.continuousAt.mul T).mul (waveD_con 1 0).continuousAt)
  have E:F 0=2*profile zero:=by simp [F,wave0,NT]
  rw [←E];apply (FC.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu;change 0<u at hu
  unfold F wrRat wr
  have zs:(0:ℂ)•force=(0:S):=by ext x;change (0:ℂ)*force x=0;simp
  simp only [wave,waveD,zero_mul,zero_add,zs,one_smul]
  field_simp [ofReal_ne_zero.mpr hu.ne'] <;>ring
theorem wr_transport {x:ℝ} (p:x∈Ioc (0:ℝ) 1):wrRat x=wrRat 1:=by
  have C:ContinuousOn wrRat (Icc x 1):=wr_cont.continuousOn.div Complex.continuous_ofReal.continuousOn (fun y hy=>ofReal_ne_zero.mpr (p.1.trans_le hy.1).ne')
  have H:∀y∈Ioo x 1,HasDerivAt wrRat 0 y:=fun y hy=>wr_deriv ⟨p.1.trans hy.1,hy.2⟩
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.2 C H intervalIntegrable_const
  have z:wrRat 1-wrRat x=0:=by simpa using E.symm
  exact (sub_eq_zero.mp z).symm
theorem horizon_transfer:wr 1=2*profile zero:=by
  have E:∀ᶠ u:ℝ in 𝓝[>] 0,wrRat u=wrRat 1:=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one:(0:ℝ)<1))] with u p q;exact wr_transport ⟨p,q.le⟩
  have eq:=tendsto_nhds_unique (tendsto_const_nhds (x:=wrRat 1)) (wr_uv.congr' E)
  simpa [wrRat] using eq
#print axioms horizon_transfer
end AdS5CFT4.Gauge.Chaos.Star
