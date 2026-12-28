import AdS5CFT4.Gauge.BFThermalMixedEnergy
/-! The mixed boundary term is the finite variational boundary work,
not an arbitrary change of sign of the scalar energy. Assume the
physical BF asymptotic data and enough logarithmic flux regularity.
The exact original UV canonical variation after the two counterterms
is 2(Y/ell−P)δY−2κ αδα; its limit is 2(β−κ α)δα. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
theorem actual_counterterm_variation {T mScale Yv v α dα k:ℝ} (e:ℝ):
    HasDerivAt (fun t=>(Yv+t*v)^2/ell T mScale e-k*(α+t*dα)^2)
      (2*Yv/ell T mScale e*v-2*k*α*dα) 0:=by
  have A:HasDerivAt (fun t:ℝ=>Yv+t*v) v 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add Yv
  have B:HasDerivAt (fun t:ℝ=>α+t*dα) dα 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const dα).const_add α
  apply (((A.pow 2).div_const (ell T mScale e)).sub ((B.pow 2).const_mul k)).congr_deriv
  simp
  <;>ring
theorem actual_mixed_variation_limit {T mScale α β dα k:ℝ}(Tp:0<T)(mp:0 < mScale)
    (Y P v:ℝ→ℝ)
    (A:Tendsto (fun z=>Y z-α*ell T mScale z) (𝓝[>] (0:ℝ)) (𝓝 β))
    (B:Tendsto (fun z=>(P z-α)*ell T mScale z) (𝓝[>] (0:ℝ)) (𝓝 0))
    (H:Tendsto (fun z=>v z/ell T mScale z) (𝓝[>] (0:ℝ)) (𝓝 dα)):
    Tendsto (fun z=>2*(Y z/ell T mScale z-P z)*v z-2*k*α*dα) (𝓝[>] (0:ℝ))
      (𝓝 (2*(β-k*α)*dα)):=by
  have J:=(((A.sub B).mul H).const_mul 2).sub_const (2*k*α*dα)
  simp only [sub_zero] at J
  rw [show 2*(β*dα)-2*k*α*dα=2*(β-k*α)*dα by ring] at J
  apply J.congr'
  have E:∀ᶠ z:ℝ in 𝓝[>] 0,ell T mScale z<0:= (tendsto_atBot.1 (ell_jet_limit Tp mp) (-1)).mono (fun _ h=>lt_of_le_of_lt h (by norm_num))
  filter_upwards [E] with z hz
  field_simp [hz.ne]
  <;>ring
theorem stationarity_iff{α β k:ℝ}:(∀dα:ℝ,2*(β-k*α)*dα=0)↔β=k*α:=by
  constructor
  · intro H;linarith [H 1]
  · intro H;rw [H,sub_self];simp
#print axioms actual_counterterm_variation
#print axioms actual_mixed_variation_limit
#print axioms stationarity_iff
end AdS5CFT4.Gauge.MassThermal
