import AdS5CFT4.Gauge.SphereTensorDynamicEquation
import AdS5CFT4.Gauge.SphereTensorDynamicZero
import AdS5CFT4.Gauge.SphereTensorKubo
/-! Actual source-normalized finite-volume zero-frequency Kubo limit
on the constructed high-temperature ingoing family. The only physical
readout input is the classical EH Lorentzian prescription, not an
extra continuity assumption. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor.Dynamic
open Real Complex Filter Set
open scoped Topology ComplexConjugate
theorem actual_momentum_jet {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r)(h:8<H^2/L^2)(ω:ℝ)
    (hs:‖-I*(ω:ℂ)*H‖<1):
    HasDerivAt (momentum L H ω (harmonic L H h ω) (slopeR L H h ω))
      (8*(r:ℂ)*harmonic L H h ω r+I*(ω:ℂ)*(r:ℂ)^3*slopeR L H h ω r) r:=by
  have D:=original_divergence hl hp hr h ω hs
  have U:=harmonic_jet h (hp.trans hr) ω
  have R:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  apply (D.sub (((R.pow 3).const_mul (I*(ω:ℂ))).mul U)).congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,Complex.ofReal_one]
  ring
theorem actual_flux_jet {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r)(h:8<H^2/L^2)(ω:ℝ)
    (hs:‖-I*(ω:ℂ)*H‖<1):
    HasDerivAt (flux L H ω (harmonic L H h ω) (slopeR L H h ω)) 0 r:=by
  have U:=harmonic_jet h (hp.trans hr) ω
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r U
  have M:=actual_momentum_jet hl hp hr h ω hs
  apply (imCLM.hasFDerivAt.comp_hasDerivAt r (C.fun_mul M)).congr_deriv
  change (conj (slopeR L H h ω r)*momentum L H ω (harmonic L H h ω) (slopeR L H h ω) r+
    conj (harmonic L H h ω r)*(8*(r:ℂ)*harmonic L H h ω r+I*(ω:ℂ)*(r:ℂ)^3*slopeR L H h ω r)).im=0
  unfold momentum
  generalize harmonic L H h ω r=x
  generalize slopeR L H h ω r=y
  generalize radialP L H r=p
  have rc:((r:ℂ)^3).im=0:=by rw [←Complex.ofReal_pow];rfl
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  norm_num [rc]
  ring
theorem actual_raw_flux {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r)(h:8<H^2/L^2)(ω:ℝ)
    (hs:‖-I*(ω:ℂ)*H‖<1):
    flux L H ω (harmonic L H h ω) (slopeR L H h ω) r= -ω*H^3:=by
  let u:=harmonic L H h ω
  let v:=slopeR L H h ω
  have D:DifferentiableOn ℝ (flux L H ω u v) (Ioi H):=
    fun r hr=>(actual_flux_jet hl hp hr h ω hs).differentiableAt.differentiableWithinAt
  obtain ⟨a,A⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi H).isPreconnected D
    (fun r hr=>(actual_flux_jet hl hp hr h ω hs).deriv)
  have C:ContinuousAt (flux L H ω u v) H:=by
    have P:ContinuousAt (fun r:ℝ=>(radialP L H r:ℂ)) H:=(radialP_jet hp).ofReal_comp.continuousAt
    have U:ContinuousAt u H:=(harmonic_jet h hp ω).continuousAt
    have V:ContinuousAt v H:=slopeR_cont_horizon hp h ω
    have R:ContinuousAt (fun r:ℝ=>(r:ℂ)) H:=Complex.continuous_ofReal.continuousAt
    have M:ContinuousAt (momentum L H ω u v) H:=(P.mul V).sub ((R.pow 3 |>.const_mul (I*(ω:ℂ))).mul U)
    exact Complex.continuous_im.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp U).mul M)
  have L1:Tendsto (flux L H ω u v) (𝓝[>] H) (𝓝 a):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi H)] with r hr
    exact (A r hr).symm
  have Z:flux L H ω u v H=a:=tendsto_nhds_unique C.continuousWithinAt.tendsto L1
  change flux L H ω u v r=_
  rw [A r hr,←Z,horizon_data hl hp]
  have U:u H=1:=harmonic_horizon hp h ω
  rw [U]
  norm_num
theorem norm_source_limit {L H:ℝ}(h:8<H^2/L^2):
    Tendsto (fun ω:ℝ=>Complex.normSq (uv (H^2/L^2) h (-I*(ω:ℂ)*H))) (𝓝 0)
      (𝓝 ((sol (H^2/L^2) (by linarith) oneX)^2)):=by
  have P:Continuous (fun ω:ℝ=> -I*(ω:ℂ)*H):=by fun_prop
  have T:Tendsto (fun ω:ℝ=> -I*(ω:ℂ)*H) (𝓝 0) (𝓝 0):=by
    simpa using P.continuousAt (x:=(0:ℝ)).tendsto
  have K:=(uv_cont_zero h).comp T
  have U:=Complex.continuous_normSq.continuousAt.tendsto.comp K
  simpa [Function.comp_def,Complex.normSq_apply,pow_two] using U
theorem eventual_nonzero_source {L H:ℝ}(h:8<H^2/L^2):
    ∀ᶠ ω:ℝ in 𝓝 0,uv (H^2/L^2) h (-I*(ω:ℂ)*H)≠0:=by
  have P:0<sol (H^2/L^2) (by linarith:2<H^2/L^2) oneX:=by
    have Q:=sol_positive (by linarith:2<H^2/L^2) oneX
    linarith
  have J:= (norm_source_limit h).eventually_const_lt (sq_pos_of_pos P)
  filter_upwards [J] with ω hω
  intro E
  rw [E] at hω
  norm_num at hω
theorem unit_source_physical {L H:ℝ}(h:8<H^2/L^2)(ω:ℝ)
    (N:uv (H^2/L^2) h (-I*(ω:ℂ)*H)≠0):
    Tendsto (fun r=>harmonic L H h ω r/uv (H^2/L^2) h (-I*(ω:ℂ)*H)) atTop (𝓝 1):=by
  have T:=(source_limit L H h ω).div_const (uv (H^2/L^2) h (-I*(ω:ℂ)*H))
  change Tendsto (fun r=>harmonic L H h ω r/uv (H^2/L^2) h (-I*(ω:ℂ)*H)) atTop
    (𝓝 (uv (H^2/L^2) h (-I*(ω:ℂ)*H)/uv (H^2/L^2) h (-I*(ω:ℂ)*H))) at T
  rwa [div_self N] at T
theorem dynamic_Kubo {L H G r:ℝ}(hl:0<L)(hp:0<H)(hg:0<G)(hr:H<r)(h:8<H^2/L^2):
    Tendsto (fun ω:ℝ=> -flux L H ω (harmonic L H h ω) (slopeR L H h ω) r /
      (16*π*G*ω*Complex.normSq (uv (H^2/L^2) h (-I*(ω:ℂ)*H))))
      (𝓝[≠] 0) (𝓝 (eta H G (physicalResponse L H (by linarith) H))):=by
  have N:sol (H^2/L^2) (by linarith:2<H^2/L^2) oneX≠0:=by
    have P:=sol_positive (by linarith:2<H^2/L^2) oneX
    linarith
  have D:=norm_source_limit h
  have D':Tendsto (fun ω:ℝ=>16*π*G*Complex.normSq (uv (H^2/L^2) h (-I*(ω:ℂ)*H)))
      (𝓝[≠] 0) (𝓝 (16*π*G*(sol (H^2/L^2) (by linarith) oneX)^2)):=
    (D.const_mul _).mono_left nhdsWithin_le_nhds
  have P:0<16*π*G*(sol (H^2/L^2) (by linarith:2<H^2/L^2) oneX)^2:=by
    exact mul_pos (by positivity) (sq_pos_of_ne_zero N)
  have T:Tendsto (fun ω:ℝ=>H^3/(16*π*G*Complex.normSq (uv (H^2/L^2) h (-I*(ω:ℂ)*H))))
      (𝓝[≠] 0) (𝓝 (H^3/(16*π*G*(sol (H^2/L^2) (by linarith) oneX)^2))):=
    tendsto_const_nhds.div D' P.ne' 
  have A:physicalResponse L H (by linarith:2<H^2/L^2) H=1/sol (H^2/L^2) (by linarith) oneX:=by
    rw [response_horizon hp]
    unfold normalized
    rw [sol_horizon]
  rw [A,eta]
  have R:H^3/(16*π*G*(sol (H^2/L^2) (by linarith:2<H^2/L^2) oneX)^2)=
    H^3/(16*π*G)*(1/sol (H^2/L^2) (by linarith) oneX)^2:=by ring
  rw [←R]
  apply T.congr'
  have Hc:Continuous (fun ω:ℝ=>‖-I*(ω:ℂ)*H‖):=by fun_prop
  have Q:∀ᶠ ω:ℝ in 𝓝 0,‖-I*(ω:ℂ)*H‖<1:=by
    have J:=Hc.continuousAt (x:=(0:ℝ)).tendsto
    exact J.eventually_lt_const (by norm_num)
  filter_upwards [Q.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with ω hω hn
  have hn':ω≠0:=by simpa using hn
  rw [actual_raw_flux hl hp hr h ω hω]
  generalize Complex.normSq (uv (H^2/L^2) h (-I*(ω:ℂ)*H))=k
  by_cases E:k=0
  · simp [E]
  · field_simp [Real.pi_ne_zero,hg.ne',hn',E] <;>ring
#print axioms actual_raw_flux
#print axioms unit_source_physical
#print axioms dynamic_Kubo
end AdS5CFT4.Gauge.SphereTensor.Dynamic
