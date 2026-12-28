import AdS5CFT4.Gauge.BjorkenSTULateODE
import AdS5CFT4.Gauge.BjorkenSTUViscous
import AdS5CFT4.Gauge.BjorkenSTUIdeal
/-! Actual late-time viscous three-charge local equilibrium flow.
Pull the actual regular autonomous Y(x) back using x=τ^(-2/3),
s(τ)=Y(x)/τ, j_i(τ)=J_i/τ. Independently computed temperature
homogeneity gives the exact nonlinear first-gradient row; the true
covariant stress and three R-current Ward identities follow. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def chargeLateS (Y:ℝ→ℝ) (τ:ℝ):ℝ:=cool τ^3*Y (lateClock τ)
theorem chargeLateS_jet {L:ℝ} (lp:0<L) (j:Charge) {Y:ℝ→ℝ} {τ:ℝ} (h:0<τ)
    (sp:0<Y (lateClock τ)) (tp:0<stuTemp L (Y (lateClock τ)) j)
    (D:HasDerivAt Y (stuLateRHS L j (Y (lateClock τ))) (lateClock τ)):
    HasDerivAt (chargeLateS Y)
      (viscRHS L (chargeLateS Y τ) (idealJ j τ) τ) τ:=by
  have E:=D.comp τ (lateClock_d h)
  apply (((cool_d h).pow 3).fun_mul E).congr_deriv
  unfold viscRHS chargeLateS idealJ
  rw [(scaled_stu lp (cool_pos h) sp j).2.1]
  unfold stuLateRHS cool
  let r:=root3 τ
  let Y0:=Y (lateClock τ)
  let T0:=stuTemp L Y0 j
  have R:r^3=τ:=root3_cube h
  have rpos:0<r:=root3_pos h
  have Tpos:0<T0:=tp
  norm_num only [Nat.cast_ofNat,show (3:ℕ)-1=2 by decide,Pi.pow_apply,Function.comp_apply]
  change 3*(1/r)^2*(-(1/r)/(3*τ))*Y0+(1/r)^3*((-Y0/(2*Real.pi*T0))*(-2/(3*τ*r^2)))=
      -((1/r)^3*Y0)/τ+((1/r)^3*Y0)/(3*Real.pi*(1/r*T0)*τ^2)
  rw [←R]
  field_simp [rpos.ne',Tpos.ne',Real.pi_ne_zero] <;>ring
theorem chargeLateJ_jet (j:Charge) (i:Fin 3) {τ:ℝ} (h:0<τ):
    HasDerivAt (fun t=>idealJ j t i) (-idealJ j τ i/τ) τ:=by
  apply (((cool_d h).pow 3).mul_const (j i)).congr_deriv
  unfold idealJ scaleJ
  field_simp [h.ne'] <;>ring
theorem chargeLate_comoving_jet {L:ℝ} (j:Charge) {Y:ℝ→ℝ} {τ:ℝ} (h:0<τ)
    (sp:0<Y (lateClock τ)) (tp:0<stuTemp L (Y (lateClock τ)) j)
    (D:HasDerivAt Y (stuLateRHS L j (Y (lateClock τ))) (lateClock τ)):
    HasDerivAt (fun t=>Y (lateClock t))
      (Y (lateClock τ)/(3*Real.pi*stuTemp L (Y (lateClock τ)) j*τ*(root3 τ)^2)) τ:=by
  apply (D.comp τ (lateClock_d h)).congr_deriv
  unfold stuLateRHS
  field_simp [h.ne',tp.ne',Real.pi_ne_zero,(root3_pos h).ne'] <;>ring
theorem actual_charged_late {L sInf:ℝ} (lp:0<L) (sp:0<sInf) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<sInf):
    ∃Y:ℝ→ℝ,Y 0=sInf ∧
      (∀ᶠ τ in atTop,0<τ ∧ 0 < chargeLateS Y τ ∧
        (∀i:Fin 3,0 ≤ idealJ j τ i ∧ idealJ j τ i<chargeLateS Y τ) ∧
        0<Temp (backQ (chargeLateS Y τ) (idealJ j τ)) L (backH (chargeLateS Y τ) (idealJ j τ)) ∧
        (∀X:Point,X 0=τ→
          (∀ν:Axis,divStress (viscE L (chargeLateS Y) (idealJ j))
            (viscPL L (chargeLateS Y) (idealJ j)) (viscPT L (chargeLateS Y) (idealJ j)) X ν=0) ∧
          (∀i:Fin 3,currentDivergence (fun t=>stuCharge L (idealJ j t) i) X=0)) ∧
        HasDerivAt (fun t=>t*stuEntropy (chargeLateS Y t))
          (4*chargeLateS Y τ/(3*stuTemp L (chargeLateS Y τ) (idealJ j τ)*τ)) τ ∧
        0<4*chargeLateS Y τ/(3*stuTemp L (chargeLateS Y τ) (idealJ j τ)*τ)) ∧
      Tendsto (fun τ=>τ*chargeLateS Y τ) atTop (𝓝 sInf) :=by
  obtain ⟨Y,Y0,δ,dp,D⟩:=charged_late_solution lp sp j jp js
  have E:∀ᶠ τ:ℝ in atTop,lateClock τ∈Ioo (-δ) δ:=
    (lateClock_limit.mono_right nhdsWithin_le_nhds).eventually (Ioo_mem_nhds (by linarith) dp)
  refine ⟨Y,Y0,?_,?_⟩
  · filter_upwards [E,eventually_gt_atTop (0:ℝ)] with τ hx h
    obtain ⟨p,l,V⟩:=D (lateClock τ) hx
    have tp:=stu_positive_low lp p j jp l
    have up:=cool_pos h
    have P:0 < chargeLateS Y τ:=by unfold chargeLateS;positivity
    have Jn(i:Fin 3):0 ≤ idealJ j τ i:=by unfold idealJ scaleJ;positivity [jp i]
    have Jl(i:Fin 3):idealJ j τ i < chargeLateS Y τ:=by unfold idealJ scaleJ chargeLateS;exact mul_lt_mul_of_pos_left (l i) (by positivity)
    have T:=stu_positive_low lp P (idealJ j τ) Jn Jl
    have S:=chargeLateS_jet lp j h p tp V
    have W:=actual_entropy_rate h P T S
    refine ⟨h,P,fun i=>⟨Jn i,Jl i⟩,(stu_stable_low lp P (idealJ j τ) Jn Jl).1,?_,W.1,W.2⟩
    intro X ex
    have hX:0<X 0:=ex.symm ▸ h
    have P0:0 < chargeLateS Y (X 0):=ex.symm ▸ P
    have T0:0<stuTemp L (chargeLateS Y (X 0)) (idealJ j (X 0)):=ex.symm ▸ T
    have S0:HasDerivAt (chargeLateS Y) (viscRHS L (chargeLateS Y (X 0)) (idealJ j (X 0)) (X 0)) (X 0):=ex.symm ▸ S
    apply (actual_viscous_Ward lp hX P0 T0 S0 (fun i=>chargeLateJ_jet j i hX)).mpr
    exact ⟨rfl,fun i=>rfl⟩
  · have A:(0:ℝ)∈Ioo (-δ) δ:=⟨by linarith,dp⟩
    have C:=((D 0 A).2.2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    rw [Y0] at C
    apply (C.comp lateClock_limit).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with τ h
    unfold chargeLateS
    rw [cool_cube h]
    field_simp [h.ne'] <;>rfl
#print axioms chargeLateS_jet
#print axioms actual_charged_late
end AdS5CFT4.Gauge.Bjorken
