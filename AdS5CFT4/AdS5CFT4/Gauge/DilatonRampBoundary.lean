import AdS5CFT4.Gauge.DilatonRampProfile
/-! Horizon regularity chooses the integration constant of the actual
homogeneous massless wave; an arbitrary additive boundary source is
then fixed by the true UV limit. No other static radial solution is
being postulated. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatonRamp
open Real Filter Set
open AdS5CFT4.Gauge
open scoped Topology
theorem exteriorLapse {H r:ℝ}(hp:0<H)(rp:H<r):
    0<Vaidya.f 1 (H^4) r:=by
  have R:=hp.trans rp
  have E:Vaidya.f 1 (H^4) r=(r-H)*(r+H)*(r^2+H^2)/r^2:=by
    unfold Vaidya.f
    field_simp [R.ne'] <;>ring
  rw [E]
  positivity [sub_pos.mpr rp]
def trialMomentum(H ε:ℝ)(B:ℝ→ℝ)(r:ℝ):ℝ:=VaidyaKG.momentumR 1 (H^4) r ε (B r)
theorem true_horizon_charge {H:ℝ}(hp:0<H)(ε:ℝ)(B:ℝ→ℝ)(C:ContinuousAt B H):
    ContinuousAt (trialMomentum H ε B) H∧trialMomentum H ε B H= -ε*H^3:=by
  constructor
  · unfold trialMomentum VaidyaKG.momentumR VaidyaKG.weight Vaidya.f
    fun_prop (disch:=positivity)
  · unfold trialMomentum VaidyaKG.momentumR VaidyaKG.weight Vaidya.f
    field_simp [hp.ne'] <;>ring
theorem uniqueness_reg_derivative {H:ℝ}(hp:0<H)(ε:ℝ)(ψ B:ℝ→ℝ)
    (JB:∀r>H,DifferentiableAt ℝ B r)(C:ContinuousAt B H)
    (E:∀r>H,VaidyaKG.rawEL 1 0 0 (fun _=>H^4) (fun v r=>ε*v+ψ r) (fun _ _=>ε) (fun _ r=>B r) 0 r=0):
    ∀r>H,B r=ε*V H r:=by
  have D(r:ℝ)(hr:H<r):DifferentiableAt ℝ (trialMomentum H ε B) r:=by
    have R:=hp.trans hr
    have A:=JB r hr
    unfold trialMomentum VaidyaKG.momentumR VaidyaKG.weight Vaidya.f
    fun_prop (disch:=positivity)
  have D0(r:ℝ)(hr:H<r):deriv (trialMomentum H ε B) r=0:=by
    have F:=E r hr
    unfold VaidyaKG.rawEL VaidyaKG.force VaidyaKG.massTerm at F
    simp [VaidyaKG.momentumV,deriv_const] at F
    exact F
  let r0:=H+1
  have M:EqOn (trialMomentum H ε B) (fun _=>trialMomentum H ε B r0) (Ioi H):=
    isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
      (fun r hr=>(D r hr).differentiableWithinAt)
      (fun r hr=>(differentiableAt_const _).differentiableWithinAt)
      (fun r hr=>by rw [D0 r hr,deriv_const])
      (show r0∈Ioi H from by change H<H+1;linarith) rfl
  have J:=((true_horizon_charge hp ε B C).1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H)))
  have K:Tendsto (trialMomentum H ε B) (𝓝[>] H) (𝓝 (trialMomentum H ε B r0)):=by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (M hr).symm
  have L:=tendsto_nhds_unique J K
  rw [(true_horizon_charge hp ε B C).2] at L
  intro r hr
  have P:=hp.trans hr
  have Q:=M hr
  change trialMomentum H ε B r=trialMomentum H ε B r0 at Q
  rw [←L] at Q
  have R:=actual_radial_momentum hp P ε 0
  change VaidyaKG.momentumR 1 (H^4) r ε (ε*V H r)= -ε*H^3 at R
  unfold trialMomentum VaidyaKG.momentumR at Q
  unfold VaidyaKG.momentumR at R
  have W:VaidyaKG.weight 1 r≠0:=by unfold VaidyaKG.weight;positivity
  have F:=exteriorLapse hp hr
  have Z:=mul_left_cancel₀ (neg_ne_zero.mpr W) (Q.trans R.symm)
  have Z':Vaidya.f 1 (H^4) r*B r=Vaidya.f 1 (H^4) r*(ε*V H r):=by linarith
  exact mul_left_cancel₀ F.ne' Z'
theorem unique_profile {H:ℝ}(hp:0<H)(ε:ℝ)(ψ B:ℝ→ℝ)
    (JA:∀r>H,HasDerivAt ψ (B r) r)(JB:∀r>H,DifferentiableAt ℝ B r)(C:ContinuousAt B H)
    (E:∀r>H,VaidyaKG.rawEL 1 0 0 (fun _=>H^4) (fun v r=>ε*v+ψ r) (fun _ _=>ε) (fun _ r=>B r) 0 r=0)
    (UV:Tendsto ψ atTop (𝓝 0)):
    ∀r>H,ψ r=ε*profile H r:=by
  have J:=uniqueness_reg_derivative hp ε ψ B JB C E
  let r0:=H+1
  let P:=fun r:ℝ=>ψ r-ε*profile H r
  have D(r:ℝ)(hr:H<r):HasDerivAt P 0 r:=by
    have Q:= (JA r hr).sub ((actual_profile_jet hp (hp.trans hr)).const_mul ε)
    rw [J r hr,sub_self] at Q
    exact Q
  have C':EqOn P (fun _=>P r0) (Ioi H):=
    isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi
      (fun r hr=>(D r hr).differentiableAt.differentiableWithinAt)
      (fun r hr=>(differentiableAt_const _).differentiableWithinAt)
      (fun r hr=>by rw [(D r hr).deriv,deriv_const])
      (show r0∈Ioi H from by change H<H+1;linarith) rfl
  have U:Tendsto P atTop (𝓝 0):=by unfold P;simpa using UV.sub ((UV_profile H).const_mul ε)
  have V:Tendsto P atTop (𝓝 (P r0)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop H] with r hr
    exact (C' hr).symm
  have W:=tendsto_nhds_unique U V
  intro r hr
  have F:=C' hr
  change P r=P r0 at F
  rw [←W] at F
  exact sub_eq_zero.mp F
#print axioms unique_profile
end AdS5CFT4.Gauge.DilatonRamp
