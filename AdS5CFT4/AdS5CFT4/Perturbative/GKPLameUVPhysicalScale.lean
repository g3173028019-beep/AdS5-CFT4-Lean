import AdS5CFT4.Perturbative.GKPLameEuclideanUV
import AdS5CFT4.Perturbative.GKPLameEuclideanPhysical

/-! Match the normalized UV action to the actual period transfer, thereby
establishing its first high-Euclidean-frequency term in the original
folded string geometry. The result is for one bosonic fluctuation
sector, not the full GS one-loop sum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set MeasureTheory
open scoped Topology Interval

theorem uvInv_actual(p:Modulus){h:ℝ}(H:0<h)(x:ℝ):
    (euProduct p (-1/h) x)⁻¹=h*uvInv p h x:=by
  have W:euProduct p (-1/h) x=(1+h*uvR p x)/h:=by
    unfold uvR euProduct
    field_simp [H.ne'] <;>ring
  rw [W,inv_div,div_eq_mul_inv]
  unfold uvInv
  rw [max_eq_left H.le]

theorem uvRad_actual(p:Modulus){h:ℝ}(H:0<h):
    uvRad p h=sqrt h*h*euRate p (-1/h):=by
  have A:0≤uvRad p h:=sqrt_nonneg _
  have B:0≤sqrt h*h*euRate p (-1/h):=by positivity [euRate_pos p (show -1/h≤0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) H.le)]
  apply (sq_eq_sq₀ A B).mp
  have S:uvRad p h^2=(1+p.k^2*h)*(1+h)*(1+(1+p.k^2)*h):=by
    unfold uvRad
    rw [max_eq_left H.le,sq_sqrt (by positivity)]
  rw [S,mul_pow,mul_pow,sq_sqrt H.le,euRate_sq p (show -1/h≤0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) H.le)]
  unfold euCubic
  field_simp [H.ne'] <;>ring

theorem uvAction_actual(p:Modulus){h:ℝ}(H:0<h):
    uvAction p h=sqrt h*euPeriodAction p (-1/h):=by
  unfold uvAction euPeriodAction euIntegral
  simp_rw [uvInv_actual p H]
  rw [intervalIntegral.integral_const_mul,uvRad_actual p H]
  unfold uvIntegral
  ring

theorem actual_eu_period_uv(p:Modulus):
    Tendsto (fun h:ℝ=>(sqrt h*euPeriodAction p (-1/h)-euFullPeriod p)/h) (𝓝[>] 0)
      (𝓝 (∫x in (0:ℝ)..euFullPeriod p,potential p x/2)):=by
  apply (uvAction_slope p).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h H
  rw [uvAction_actual p (show 0<h from H)]

#print axioms actual_eu_period_uv
end AdS5CFT4.Perturbative.GKP.Lame
