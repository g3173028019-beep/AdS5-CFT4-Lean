import AdS5CFT4.Gauge.CylinderKinkBPST
/-! The Weyl chart is not merely formal: every nonzero flat
quaternion has its actual cylinder radial time and unit angle,
and the center parameter gives the positive BPST size. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron.Weyl
open Quaternion Real
open scoped Quaternion
def radialNorm(x:ℍ[ℝ]):ℝ:=sqrt (Quaternion.normSq x)
def inverseT(R:ℝ)(x:ℍ[ℝ]):ℝ:=R*Real.log (radialNorm x)
def inverseQ(x:ℍ[ℝ]):ℍ[ℝ]:=(radialNorm x)⁻¹ • star x
theorem actual_inverse {R:ℝ}(hr:R≠0){x:ℍ[ℝ]}(hx:0<Quaternion.normSq x):
    Quaternion.normSq (inverseQ x)=1∧position R (inverseT R x) (inverseQ x)=x:=by
  have H:0<radialNorm x:=Real.sqrt_pos.2 hx
  have P:radialNorm x^2=Quaternion.normSq x:=Real.sq_sqrt hx.le
  have Q:radius R (inverseT R x)=radialNorm x:=by
    unfold radius inverseT
    rw [mul_div_cancel_left₀ _ hr,Real.exp_log H]
  constructor
  · rw [inverseQ,Quaternion.normSq_smul,Quaternion.normSq_star,←P]
    field_simp [H.ne']
  · rw [position,Q,inverseQ,Quaternion.star_smul,star_star,smul_smul,mul_inv_cancel₀ H.ne',one_smul]
theorem inverse_size {R ρ:ℝ}(hr:R≠0)(hp:0<ρ):
    radius R (R*Real.log ρ)=ρ:=by
  unfold radius
  rw [mul_div_cancel_left₀ _ hr,Real.exp_log hp]
#print axioms actual_inverse
#print axioms inverse_size
end AdS5CFT4.Gauge.CylinderSphaleron.Weyl
