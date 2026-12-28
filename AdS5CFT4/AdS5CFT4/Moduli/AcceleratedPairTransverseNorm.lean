import AdS5CFT4.Moduli.AcceleratedPairTransverseMode
/-! Actual physical symplectic norm read through the original transverse
coordinate Y, normalized by the same action T L². The interior global
mode is smooth across the horizons. This norm is not a choice of
Hawking-state occupation or of a quantum entangled vacuum. -/
noncomputable section
namespace AdS5CFT4.Moduli.AcceleratedPair
open Real MeasureTheory Set Filter
open scoped Interval
def physicalCurrent(b τ σ:ℝ):ℝ:=
 let Y:=physicalTransverse b (mode cosGround)
 let Z:=physicalTransverse b (mode sinGround)
 (Y τ σ*deriv (fun t=>Z t σ) τ-deriv (fun t=>Y t σ) τ*Z τ σ)/(depth b τ σ)^2
theorem true_current_read{b τ σ:ℝ}(hb:0<b)(hτ:τ∈patch)(hσ:σ∈patch):
 physicalCurrent b τ σ=2*(cos σ)^4:=by
 let Y:=physicalTransverse b (mode cosGround)
 let Z:=physicalTransverse b (mode sinGround)
 have N:depth b τ σ≠0:=(depth_pos hb hτ hσ).ne'
 have H1:=actual_rescaled_tau hb hτ hσ (mode cosGround) (tauD cosGroundD τ σ)
   (mode_tau_jet cosGround cosGroundD τ σ (cos_ground_jet τ))
 have H2:=actual_rescaled_tau hb hτ hσ (mode sinGround) (tauD sinGroundD τ σ)
   (mode_tau_jet sinGround sinGroundD τ σ (sin_ground_jet τ))
 change (deriv (fun t=>Y t σ) τ)/(depth b τ σ)^2=currTau b τ σ (mode cosGround τ σ) (tauD cosGroundD τ σ) at H1
 change (deriv (fun t=>Z t σ) τ)/(depth b τ σ)^2=currTau b τ σ (mode sinGround τ σ) (tauD sinGroundD τ σ) at H2
 change (Y τ σ*deriv (fun t=>Z t σ) τ-deriv (fun t=>Y t σ) τ*Z τ σ)/(depth b τ σ)^2=_
 rw [sub_div,show (Y τ σ*deriv (fun t=>Z t σ) τ)/(depth b τ σ)^2=
     Y τ σ*(deriv (fun t=>Z t σ) τ/(depth b τ σ)^2) by ring,
     show (deriv (fun t=>Y t σ) τ*Z τ σ)/(depth b τ σ)^2=
       (deriv (fun t=>Y t σ) τ/(depth b τ σ)^2)*Z τ σ by ring,H1,H2]
 unfold Y Z physicalTransverse currTau
 have E:depth b τ σ*(mode cosGround τ σ)*((tauD sinGroundD τ σ+tan τ*mode sinGround τ σ)/depth b τ σ)-
  (tauD cosGroundD τ σ+tan τ*mode cosGround τ σ)/depth b τ σ*(depth b τ σ*mode sinGround τ σ)=
   mode cosGround τ σ*tauD sinGroundD τ σ-tauD cosGroundD τ σ*mode sinGround τ σ:=by
  field_simp [N]
  <;>ring
 change _=_
 rw [E,actual_pair_current]
theorem actual_global_pair_norm{b τ:ℝ}(hb:0<b)(hτ:τ∈patch):
 (∫σ in -(π/2)..(π/2),physicalCurrent b τ σ)=3*π/4:=by
 have E:(∫σ in -(π/2)..(π/2),physicalCurrent b τ σ)=
    ∫σ in -(π/2)..(π/2),2*(cos σ)^4:=by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (π/2)] with σ hσ hs
  have S:σ∈Ioc (-(π/2)) (π/2):=by
   simpa [uIoc_of_le (by linarith [pi_pos]:(-(π/2):ℝ)≤π/2)] using hs
  exact true_current_read hb hτ ⟨S.1,lt_of_le_of_ne S.2 hσ⟩
 rw [E,intervalIntegral.integral_const_mul,actual_spatial_norm]
 ring
theorem actual_NG_norm{T L b τ:ℝ}(hb:0<b)(hτ:τ∈patch)(hT:0<T)(hL:0<L):
 T*L^2*(∫σ in -(π/2)..(π/2),physicalCurrent b τ σ)=3*π*T*L^2/4 ∧
 0<T*L^2*(∫σ in -(π/2)..(π/2),physicalCurrent b τ σ):=by
 rw [actual_global_pair_norm hb hτ]
 constructor
 · ring
 · positivity
#print axioms true_current_read
#print axioms actual_NG_norm
end AdS5CFT4.Moduli.AcceleratedPair
