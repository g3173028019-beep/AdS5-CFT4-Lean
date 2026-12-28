import AdS5CFT4.Gauge.STULongUVSecondBound
import AdS5CFT4.Gauge.STULongUVGlobalPhysical
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
structure UVResonanceControls(Q:Charge)(h:ℝ)(s k:ℂ)(y:ℝ→State15) where
  src : UVSources
  D : ℝ→(State15→L[ℂ]State15)
  δ : ℝ
  K : ℝ
  G : ℝ
  C : ℝ
  dp : 0<δ
  d1 : δ≤1
  K0 : 0≤K
  G0 : 0≤G
  C0 : 0≤C
  sourceLimit : Tendsto (fun t=>uvSourceRead (y t)) (𝓝[>] (0:ℝ)) (𝓝 src)
  operator : ∀t∈Ioo 0 δ,uvRankOperator Q h s k t=uvRankOperator Q h s k 0+t^2 • D t
  Dnorm : ∀t∈Ioo 0 δ,‖D t‖≤K
  Ddiff : ∀t∈Ioo 0 δ,‖D t-D 0‖≤K*t
  stateBound : ∀t∈Ioo 0 δ,‖y t‖≤G/sqrt t
  sourceBound : ∀t∈Ioo 0 δ,‖uvSourceRead (y t)-src‖≤C*sqrt t
  ode : ∀t∈Ioo 0 δ,HasDerivAt y ((t⁻¹:ℝ) • uvRankOperator Q h s k t (y t)) t
theorem actual_uv_resonance_controls{Q:Charge}{h:ℝ}(hp:0<h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    {δ0:ℝ}(dp:0<δ0)(y:ℝ→State15)
    (J:∀t∈Ioo 0 δ0,HasDerivAt y ((t⁻¹:ℝ) • uvRankOperator Q h s (k:ℂ) t (y t)) t):
    Nonempty (UVResonanceControls Q h s (k:ℂ) y):=by
  obtain ⟨src,SL,C,ρ,C0,rp,ρd,SB⟩:=actual_uv_source_limits hp hs hk dp y J
  obtain ⟨G,η,Gp,ep,ηd,YB⟩:=actual_uv_power_bound hp hs hk dp y J
  obtain ⟨D,K,τ,Kp,tp,τ1,AB⟩:=actual_uv_second_bound Q h hs hk
  let δ:=min ρ (min η τ)
  have δp:0<δ:=lt_min rp (lt_min ep tp)
  have δρ:δ≤ρ:=min_le_left ..
  have δη:δ≤η:=(min_le_right ..).trans (min_le_left ..)
  have δτ:δ≤τ:=(min_le_right ..).trans (min_le_right ..)
  have T(t:ℝ)(ht:t∈Ioo 0 δ):t∈Ioo 0 τ:=⟨ht.1,ht.2.trans_le δτ⟩
  exact ⟨⟨src,D,δ,K,G,C,δp,δτ.trans τ1,Kp.le,Gp.le,C0,SL,
    fun t ht=>(AB t (T t ht)).1,fun t ht=>(AB t (T t ht)).2.1,
    fun t ht=>(AB t (T t ht)).2.2,fun t ht=>YB t ht.1 (ht.2.trans_le δη),
    fun t ht=>SB t ⟨ht.1,ht.2.trans_le δρ⟩,fun t ht=>J t ⟨ht.1,ht.2.trans_le (δρ.trans ρd)⟩⟩⟩
#print axioms actual_uv_resonance_controls
end AdS5CFT4.Gauge.STULongDual
