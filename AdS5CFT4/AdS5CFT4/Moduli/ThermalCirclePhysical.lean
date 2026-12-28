import AdS5CFT4.Moduli.ThermalCircleResponse
/-! Physical Hawking temperature limit at fixed loop radius, with
the same unwrapped local time-plane domain available eventually.
The string normalization is the actual classical F1 tension. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalCircle
open Real Set Filter
open scoped Topology

def horizon (L T:ℝ):ℝ:=Real.pi*L^2*T
def thermalTrial (time:Bool)(L α R T:ℝ):ℝ:=
    subNG time (1/(2*Real.pi*α)) L (mu L (horizon L T)) R

theorem true_temperature_mu {L:ℝ}(Lp:0<L)(T:ℝ):
    mu L (horizon L T)=(Real.pi*T)^4:=by
  unfold mu horizon
  field_simp [Lp.ne']

theorem true_period {L T:ℝ}(Lp:0<L)(Tp:0<T):
    Polyakov.β L (horizon L T)=T⁻¹:=by
  unfold Polyakov.β horizon
  field_simp [Lp.ne',Tp.ne',pi_ne_zero]

theorem eventually_unwrapped {L R:ℝ}(Lp:0<L)(Rp:0<R):
    ∀ᶠ T in 𝓝[>]0,insideCigar L (horizon L T) R:=by
  have b:0<min (1/(Real.pi*R)) (1/(2*R)):=lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT b] with t ht
  have Tp:0<t:=ht.1
  have h:0<horizon L t:=by unfold horizon;positivity
  refine ⟨Lp,h,Rp,?_,?_⟩
  · have H: t<1/(Real.pi*R):=lt_of_lt_of_le ht.2 (min_le_left _ _)
    have p:0<Real.pi*R:=by positivity
    have X: t*(Real.pi*R)<1:=(lt_div_iff₀ p).mp H
    apply (lt_div_iff₀ h).mpr
    unfold horizon
    nlinarith [mul_lt_mul_of_pos_left X (show 0<L^2 by positivity)]
  · rw [true_period Lp Tp]
    have H: t<1/(2*R):=lt_of_lt_of_le ht.2 (min_le_right _ _)
    have P:0<(2:ℝ)*R:=by positivity
    have E:= (lt_div_iff₀ P).mp H
    rw [←one_div]
    apply (lt_div_iff₀ Tp).mpr
    linarith

theorem physical_small_T (time:Bool){L α R:ℝ}(Lp:0<L)(ap:0<α)(Rp:0<R):
    Tendsto (fun T=>thermalTrial time L α R T/T^4) (𝓝[>]0)
      (𝓝 ((if time then -1 else 1)*(L^2/α)*Real.pi^4*R^4/15)):=by
  have M:Tendsto (fun T:ℝ=>(Real.pi*T)^4) (𝓝[>]0) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have I:Tendsto (fun T:ℝ=>T) (𝓝[>]0) (𝓝 0):=continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (I.const_mul Real.pi).pow 4
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with T Tp
      change 0<(Real.pi*T)^4
      positivity [show 0<T from Tp]
  have X:=((physical_thermal_response time Rp Lp ap).comp M).const_mul (Real.pi^4)
  have E:Real.pi^4*((if time then -1 else 1)*(L^2/α)*R^4/15)=
      (if time then -1 else 1)*(L^2/α)*Real.pi^4*R^4/15:=by ring
  rw [E] at X
  apply X.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with T Tp
  unfold Function.comp thermalTrial
  rw [true_temperature_mu Lp]
  field_simp [Real.pi_ne_zero,(show (0:ℝ)<T from Tp).ne']

#print axioms true_temperature_mu
#print axioms eventually_unwrapped
#print axioms physical_small_T
end AdS5CFT4.Moduli.ThermalCircle
