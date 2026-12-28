import AdS5CFT4.Gauge.BjorkenSTULatePhysical
/-! Universal first viscous late-time energy coefficient at fixed
three comoving R charges. The actual initial slope of the regular
entropy solution and the derived STU first law imply
E(τ)=E∞ τ^(-4/3)-2 s∞ τ^(-2)+o(τ^(-2)) in the common density
unit. No charged gradient coefficients beyond first order enter. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
theorem chargeLate_energy_slope {L:ℝ} (lp:0<L) (j:Charge) {Y:ℝ→ℝ}
    (sp:0<Y 0) (jp:∀i,0≤j i) (js:∀i,j i<Y 0)
    (D:HasDerivAt Y (stuLateRHS L j (Y 0)) 0):
    HasDerivAt (fun x=>stuEnergy L (Y x) j) (-2*Y 0) 0:=by
  have C:∀i:Fin 3,HasDerivAt (fun _:ℝ=>j i) (0:ℝ) 0:=fun i=>hasDerivAt_const 0 (j i)
  have V:=energy_path_firstLaw lp sp D C
  apply V.congr_deriv
  have tp:=stu_positive_low lp sp j jp js
  simp only [mul_zero,zero_div,Finset.sum_const_zero,add_zero]
  unfold stuLateRHS
  field_simp [tp.ne',Real.pi_ne_zero] <;>ring
theorem chargeLate_energy_limit {L:ℝ} (lp:0<L) (j:Charge) {Y:ℝ→ℝ}
    (sp:0<Y 0) (jp:∀i,0≤j i) (js:∀i,j i<Y 0)
    (D:HasDerivAt Y (stuLateRHS L j (Y 0)) 0):
    Tendsto (fun τ:ℝ=>(viscE L (chargeLateS Y) (idealJ j) τ/(cool τ)^4-stuEnergy L (Y 0) j)/lateClock τ)
      atTop (𝓝 (-2*Y 0)):=by
  have A:=(chargeLate_energy_slope lp j sp jp js D).tendsto_slope_zero_right
  have B:Tendsto (fun x:ℝ=>(stuEnergy L (Y x) j-stuEnergy L (Y 0) j)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*Y 0)):=by
    simpa only [zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using A
  have C:∀ᶠ x in 𝓝 (0:ℝ),0<Y x:=D.continuousAt.tendsto.eventually (Ioi_mem_nhds sp)
  have P:∀ᶠ τ in atTop,0<Y (lateClock τ):=(lateClock_limit.mono_right nhdsWithin_le_nhds).eventually C
  apply (B.comp lateClock_limit).congr'
  filter_upwards [P,eventually_gt_atTop (0:ℝ)] with τ hY h
  unfold viscE chargeLateS idealJ
  rw [(scaled_stu lp (cool_pos h) hY j).1]
  change _=(cool τ^4*stuEnergy L (Y (lateClock τ)) j/cool τ^4-stuEnergy L (Y 0) j)/lateClock τ
  field_simp [(cool_pos h).ne'] <;>rfl
theorem actual_charged_energy_coefficient {L s:ℝ} (lp:0<L) (sp:0<s) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<s):
    ∃Y:ℝ→ℝ,Y 0=s ∧ (∀ᶠ τ in atTop,0<τ ∧ 0<chargeLateS Y τ ∧
        HasDerivAt (chargeLateS Y) (viscRHS L (chargeLateS Y τ) (idealJ j τ) τ) τ) ∧
      Tendsto (fun τ:ℝ=>(viscE L (chargeLateS Y) (idealJ j) τ/(cool τ)^4-stuEnergy L s j)/lateClock τ)
      atTop (𝓝 (-2*s)):=by
  obtain ⟨Y,Y0,δ,dp,D⟩:=charged_late_solution lp sp j jp js
  have H:∀ᶠ τ:ℝ in atTop,lateClock τ∈Ioo (-δ) δ:=
    (lateClock_limit.mono_right nhdsWithin_le_nhds).eventually (Ioo_mem_nhds (by linarith) dp)
  refine ⟨Y,Y0,?_,?_⟩
  · filter_upwards [H,eventually_gt_atTop (0:ℝ)] with τ hx h
    obtain ⟨p,q,V⟩:=D (lateClock τ) hx
    refine ⟨h,?_,chargeLateS_jet lp j h p (stu_positive_low lp p j jp q) V⟩
    unfold chargeLateS;positivity [cool_pos h]
  · obtain ⟨a,b,c⟩:=D 0 ⟨by linarith,dp⟩
    simpa only [Y0] using chargeLate_energy_limit lp j a jp b c
#print axioms chargeLate_energy_slope
#print axioms actual_charged_energy_coefficient
end AdS5CFT4.Gauge.Bjorken
