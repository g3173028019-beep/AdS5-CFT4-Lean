import AdS5CFT4.Gauge.FLRWBoundaryBranches
import AdS5CFT4.Gauge.FLRWdeSitter
/-! Actual exponential metric solutions of the chosen classical
mixed boundary equation, at zero normalizable mass and independently
specified constant matter vacuum energy. The nonzero zero-source
branch is driven by the actual curvature anomaly. This is not a
stability theorem or a dynamical four-dimensional gravity inference
from standard Dirichlet AdS/CFT. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real

theorem actual_dS_velocity_acceleration(H t:ℝ):
    HasDerivAt (dSscale H) (H*dSscale H t) t ∧
    HasDerivAt (fun y=>H*dSscale H y) (H^2*dSscale H t) t:=by
  refine ⟨actual_dS_scale_jet H t,?_⟩
  simpa [pow_two,mul_assoc] using (actual_dS_scale_jet H t).const_mul H

theorem actual_dS_mixed_solution {L G4 G5 H Λ ρ:ℝ}(g5:G5≠0)(t:ℝ):
    let a:=dSscale H t
    let v:=H*a
    let w:=H^2*a
    (mixedEinstein a v w 0+Λ= -(8*π*G4)*(ρ+blackEnergy L G5 0 a v) ∧
      ∀i:Ix4,i≠0→mixedEinstein a v w i+Λ=
        8*π*G4*(-ρ+blackPressure L G5 0 a v w)) ↔
    H^2-anomalyCoupling L G4 G5*H^4=Λ/3+8*π*G4*ρ/3:=by
  dsimp only
  have an:dSscale H t≠0:=(exp_pos _).ne'
  have h:(H*dSscale H t)/dSscale H t=H:=mul_div_cancel_right₀ _ an
  have j:(H^2*dSscale H t)/dSscale H t=H^2:=mul_div_cancel_right₀ _ an
  have K:=actual_dS_stress L H g5 an
  have rad:radiation L G5 0 (dSscale H t)=0:=by simp [radiation]
  rw [actual_Einstein_time,h]
  constructor
  · intro A
    have E:=A.1
    rw [blackEnergy,rad,mul_zero,add_zero,K.1] at E
    unfold anomalyCoupling
    field_simp [g5,pi_ne_zero] at E ⊢
    linear_combination -E/8
  · intro A
    have E: -3*H^2+Λ= -(8*π*G4)*(ρ+3*L^3*H^4/(64*π*G5)):=by
      unfold anomalyCoupling at A
      field_simp [g5,pi_ne_zero] at A ⊢
      linear_combination -8*A
    constructor
    · rw [blackEnergy,rad,mul_zero,add_zero,K.1]
      exact E
    · intro i hi
      rw [actual_Einstein_space _ _ _ i hi,h,mul_div_assoc,j,blackPressure,rad,add_zero,K.2]
      linear_combination E

theorem actual_zero_source_expanding_branch {L G4 G5:ℝ}(lp:0<L)(g4:0<G4)(g5:0<G5):
    let H:=sqrt (1/anomalyCoupling L G4 G5)
    0<H ∧ ∀t:ℝ,
      let a:=dSscale H t
      let v:=H*a
      let w:=H^2*a
      mixedEinstein a v w 0= -(8*π*G4)*blackEnergy L G5 0 a v ∧
      ∀i:Ix4,i≠0→mixedEinstein a v w i=8*π*G4*blackPressure L G5 0 a v w:=by
  let β:=anomalyCoupling L G4 G5
  have bp:0<β:=by unfold β anomalyCoupling;positivity
  let H:=sqrt (1/β)
  have hp:0<H:=sqrt_pos.mpr (by positivity)
  have Hsq:H^2=1/β:=sq_sqrt (by positivity)
  have Q:H^2-β*H^4=0:=(anomaly_driven_curvature bp).mpr (Or.inr Hsq)
  refine ⟨hp,fun t=>?_⟩
  have E: H^2-anomalyCoupling L G4 G5*H^4=(0:ℝ)/3+8*π*G4*0/3:=by simpa using Q
  simpa only [add_zero,zero_add,neg_zero] using (actual_dS_mixed_solution (H:=H) g5.ne' t).mpr E

#print axioms actual_dS_velocity_acceleration
#print axioms actual_dS_mixed_solution
#print axioms actual_zero_source_expanding_branch
end AdS5CFT4.Gauge.FLRW
