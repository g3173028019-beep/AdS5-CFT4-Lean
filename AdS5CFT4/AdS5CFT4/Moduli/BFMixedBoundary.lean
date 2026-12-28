import AdS5CFT4.Moduli.BFMixedNorm
/-! Mixed/double-trace boundary condition for the actual BF-saturating
scalar ψ=z²K₀(pz). We use the log(1/(μz)) source convention, independent
of scheme-dependent contact terms. A finite mixed constant κ produces
one selected regular radially-normalizable tachyon scale
p*=μ exp(C−κ)>0, with C the previously measured log constant. This is a
boundary deformation, NOT an instability of undeformed N=4 SYM. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFMixed
open Real Filter Set MeasureTheory
open scoped Topology

def sourceRead(p μ z:ℝ):ℝ:=BFmode p z/(z^2*(-log (μ*z)))
def responseRead(p μ z:ℝ):ℝ:=BFmode p z/z^2+log (μ*z)
def responseCoefficient(p μ:ℝ):ℝ:=logConstant+log (μ/p)

theorem radial_scale_tendsto {p:ℝ}(pp:0<p):Tendsto (fun z=>p*z) (𝓝[>] 0) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((show Tendsto (fun z:ℝ=>z) (𝓝 0) (𝓝 0) from tendsto_id).const_mul p).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_pos pp hz

theorem measured_response {p μ:ℝ}(pp:0<p)(mp:0<μ):
    Tendsto (responseRead p μ) (𝓝[>] 0) (𝓝 (responseCoefficient p μ)):=by
  have h:=(actual_log_constant_limit.comp (radial_scale_tendsto pp)).add_const (log (μ/p))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  unfold responseRead BFmode
  rw [Function.comp_apply,show z^2*K0 (p*z)/z^2=K0 (p*z) by field_simp [(mem_Ioi.mp hz).ne']]
  rw [log_mul pp.ne' (mem_Ioi.mp hz).ne',log_mul mp.ne' (mem_Ioi.mp hz).ne',log_div mp.ne' pp.ne']
  ring

theorem measured_source {p μ:ℝ}(pp:0<p)(mp:0<μ):Tendsto (sourceRead p μ) (𝓝[>] 0) (𝓝 1):=by
  have h: Tendsto (fun z=> -log (μ*z)) (𝓝[>] 0) atTop:=
    (tendsto_neg_atTop_iff.mpr (tendsto_log_nhdsGT_zero.comp (radial_scale_tendsto mp)))
  have d:=(measured_response pp mp).div_atTop h
  have q:=d.const_add 1
  simp only [add_zero] at q
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin,h.eventually_gt_atTop (0:ℝ)] with z hz hl
  unfold sourceRead responseRead BFmode
  have e: -log (μ*z)≠0:=hl.ne'
  have e':log (μ*z)≠0:=by intro h;rw [h,neg_zero] at e;exact e rfl
  have e'':log (z*μ)≠0:=by simpa [mul_comm] using e'
  field_simp [(mem_Ioi.mp hz).ne',e,e',e'']
  <;>ring

def mixedCondition(p μ κ:ℝ):Prop:=Tendsto (sourceRead p μ) (𝓝[>] 0) (𝓝 1)∧
  Tendsto (responseRead p μ) (𝓝[>] 0) (𝓝 κ)
def poleScale(μ κ:ℝ):ℝ:=μ*exp (logConstant-κ)

theorem mixed_scale_iff {p μ κ:ℝ}(pp:0<p)(mp:0<μ):mixedCondition p μ κ↔p=poleScale μ κ:=by
  have a:=measured_source pp mp
  have b:=measured_response pp mp
  constructor
  · intro h
    have e:responseCoefficient p μ=κ:=tendsto_nhds_unique b h.2
    unfold responseCoefficient at e
    have l:log (μ/p)=κ-logConstant:=by linarith
    have q:(μ/p)=exp (κ-logConstant):=by rw [←l,exp_log (div_pos mp pp)]
    unfold poleScale
    rw [show logConstant-κ= -(κ-logConstant) by ring,exp_neg,←q]
    field_simp [mp.ne',pp.ne']
  · intro e
    have r:responseCoefficient p μ=κ:=by
      rw [e,responseCoefficient,poleScale,show μ/(μ*exp (logConstant-κ))=(exp (logConstant-κ))⁻¹ by field_simp [mp.ne'],log_inv,log_exp]
      ring
    exact ⟨a, r ▸ b⟩

/-- A selected negative m² branch for every finite real mixed condition.
The true radial norm and the true BF mode equation are inherited from
independent integral identities, not from a formal K₀ asymptotic. -/
theorem selected_normalizable_tachyon {μ κ:ℝ}(mp:0<μ):
    ∃p:ℝ,0<p∧mixedCondition p μ κ∧ -p^2<0∧
      IntegrableOn (fun z=>z*K0 (p*z)^2) (Ioi (0:ℝ))∧
      (∫z in Ioi (0:ℝ),z*K0 (p*z)^2)=1/(2*p^2)∧
      (∀z:ℝ,0<z→z^2*deriv (deriv (BFmode p)) z-3*z*deriv (BFmode p) z+4*BFmode p z-p^2*z^2*BFmode p z=0)∧
      ∀q:ℝ,0<q→mixedCondition q μ κ→q=p:=by
  let p:=poleScale μ κ
  have pp:0<p:=by unfold p poleScale;positivity
  refine ⟨p,pp,(mixed_scale_iff pp mp).mpr rfl,?_,(exact_scaled_K0_norm pp).1,(exact_scaled_K0_norm pp).2,?_,?_⟩
  · exact neg_neg_of_pos (pow_pos pp 2)
  · exact fun z hz=>true_BF_radial_ODE pp hz
  · exact fun q qp h=>(mixed_scale_iff qp mp).mp h

theorem not_log_free {p μ:ℝ}(pp:0<p)(mp:0<μ):
    ¬Tendsto (sourceRead p μ) (𝓝[>] 0) (𝓝 0):=by
  intro h
  have e: (1:ℝ)=0:=tendsto_nhds_unique (measured_source pp mp) h
  norm_num at e

def runningκ(μ0 κ0 μ:ℝ):ℝ:=κ0+log (μ/μ0)

theorem invariant_pole_scale {μ0 μ:ℝ}(p0:0<μ0)(mp:0<μ)(κ0:ℝ):
    poleScale μ (runningκ μ0 κ0 μ)=poleScale μ0 κ0:=by
  unfold poleScale runningκ
  rw [show logConstant-(κ0+log (μ/μ0))=(logConstant-κ0)-log (μ/μ0) by ring,
    exp_sub,exp_log (div_pos mp p0)]
  field_simp [mp.ne',p0.ne']
  <;>ring

theorem running_jet {μ0 μ:ℝ}(p0:0<μ0)(mp:0<μ)(κ0:ℝ):
    HasDerivAt (runningκ μ0 κ0) (1/μ) μ:=by
  unfold runningκ
  apply ((((hasDerivAt_id μ).div_const μ0).log (div_ne_zero mp.ne' p0.ne')).const_add κ0).congr_deriv
  simp only [id_eq]
  field_simp [p0.ne',mp.ne']

theorem mixed_beta_inverse {μ0 μ:ℝ}(p0:0<μ0)(mp:0<μ)(κ0:ℝ)(h:runningκ μ0 κ0 μ≠0):
    μ*deriv (fun μ=> (runningκ μ0 κ0 μ)⁻¹) μ= -((runningκ μ0 κ0 μ)⁻¹)^2:=by
  have d:HasDerivAt (fun μ=>(runningκ μ0 κ0 μ)⁻¹) (-(1/μ)/(runningκ μ0 κ0 μ)^2) μ:=
    (running_jet p0 mp κ0).inv h
  rw [d.deriv]
  field_simp [mp.ne',h]
  <;>ring
#print axioms measured_response
#print axioms selected_normalizable_tachyon
#print axioms invariant_pole_scale
#print axioms mixed_beta_inverse
end AdS5CFT4.Moduli.BFMixed
