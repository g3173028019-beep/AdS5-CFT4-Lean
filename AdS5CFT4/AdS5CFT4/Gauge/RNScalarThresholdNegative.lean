import AdS5CFT4.Gauge.RNScalarThresholdTrialMove
import AdS5CFT4.Gauge.RNScalarNearContinuity
import AdS5CFT4.Gauge.RNScalarNegativeMode
/-! The actual previous logarithmic negative direction in the original
RN exterior is transported to the now complete strict-positive-T
Rayleigh family. This supplies a physical negative endpoint, not a
hypothetical sign in the intermediate value theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Filter Set MeasureTheory AdS5CFT4.Gauge.RNScalar AdS5CFT4.Moduli.Charge
open scoped Topology Interval

theorem moved_energy_match {L H a ε T lam:ℝ}(lp:0<L)(hp:0<H)(ep:0<ε)(Tp:0<T)
    (ext:a^2*L^2=6*H^6)(l0:0≤lam)(l1:lam<1)(e2:eCharge L H (lam*a)<2):
    exteriorTrialEnergy L H (lam*a) diagonalCharge (massSquared L) ε T=
      form (eCharge L H (lam*a)) (movedTrial H ε T hp ep Tp)/L^5:=by
  let t:=movedTrial H ε T hp ep Tp
  let g:=fun u=>radialDensity L H (lam*a) diagonalCharge (massSquared L) u
    (trialCore H ε T u) (trialCoreD H ε T u)
  have pairC:Continuous (fun u:ℝ=>(lam,u)):=continuous_const.prodMk continuous_id
  have Q0:= (safe_cont lp hp ep ext (T:=T) diagonalCharge (massSquared L)).comp pairC
  change Continuous (fun u:ℝ=>safeDensity L H a diagonalCharge (massSquared L) ε T lam u) at Q0
  have gc:ContinuousOn g (Icc (lo H ε T) (hi H ε T)):=by
    apply Q0.continuousOn.congr
    intro u hu
    unfold safeDensity g
    dsimp only
    rw [cap_eq l0 l1.le,show max (lo H ε T) u=u from max_eq_right hu.1]
  have Ec (u:ℝ)(hu:u∈Icc (lo H ε T) (hi H ε T)):
      radialDensity L H (lam*a) diagonalCharge (massSquared L) u (testCore H t.Y u) (testCoreD H t.Y t.DY u)=g u:=by
    have up:0<u:=hp.trans_le ((zoom_exterior ep T 0).le.trans hu.1)
    have ⟨A,B⟩:=recovered_trial (ε:=ε) (T:=T) hp up
    change radialDensity L H (lam*a) diagonalCharge (massSquared L) u
      (testCore H (moved H ε T) u) (testCoreD H (moved H ε T) (movedD H ε T) u)=g u
    rw [A,B]
  have c:ContinuousOn (fun u=>radialDensity L H (lam*a) diagonalCharge (massSquared L) u
      (testCore H t.Y u) (testCoreD H t.Y t.DY u))
      (Icc (invRadius H t.r) (invRadius H t.l)):=by
    change ContinuousOn _ (Icc (invRadius H (right H ε T)) (invRadius H (left H ε T)))
    rw [inverse_right hp ep Tp,inverse_left hp ep Tp]
    exact gc.congr Ec
  have F:=full_scaled_original_integral lp hp e2 t c
  change (∫u in invRadius H (right H ε T)..invRadius H (left H ε T),
      radialDensity L H (lam*a) diagonalCharge (massSquared L) u (testCore H t.Y u) (testCoreD H t.Y t.DY u))=_ at F
  rw [inverse_right hp ep Tp,inverse_left hp ep Tp] at F
  have G:(∫u in lo H ε T..hi H ε T,radialDensity L H (lam*a) diagonalCharge (massSquared L) u
      (testCore H t.Y u) (testCoreD H t.Y t.DY u))=∫u in lo H ε T..hi H ε T,g u:=by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (support_order ep Tp).le] at hu
    exact Ec u hu
  rw [G] at F
  exact F

theorem e_from_near {L H a:ℝ}(hp:0<H)(ext:a^2*L^2=6*H^6)(lam:ℝ):
    eCharge L H (lam*a)=2*lam^2:=by
  unfold eCharge
  rw [show (lam*a)^2*L^2=lam^2*(a^2*L^2) by ring,ext]
  field_simp [hp.ne'] <;>ring

theorem actual_negative_endpoint {L H a:ℝ}(lp:0<L)(hp:0<H)(ext:a^2*L^2=6*H^6):
    ∃e∈Ioo (1/8:ℝ) 2,∃t:Trial,form e t<0:=by
  have V:betaIR L H a diagonalCharge (massSquared L)*(7:ℝ)^2< -12:=by
    rw [actual20prime_BF lp hp ext]
    norm_num
  obtain ⟨ε,ep,_,_,neg⟩:=arbitrarily_local_negative lp hp (by norm_num : (0:ℝ)<7)
    (by norm_num : (0:ℝ)<1) ext diagonalCharge (massSquared L) V
  have near:=actual_near_extremal_negative lp hp ep (by norm_num:(0:ℝ)<7) ext neg
  have W:∀ᶠ lam:ℝ in 𝓝[<] (1:ℝ),1/2<lam ∧ lam<1 ∧
      actualStaticEnergy L H (lam*a) diagonalCharge (massSquared L) (compactTrial H ε 7)<0:=by
    filter_upwards [near,self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(1/2:ℝ)<1))]
      with lam h l1 l0
    exact ⟨l0,l1,h.2.2⟩
  obtain ⟨lam,l0,l1,N⟩:=W.exists
  let e:=eCharge L H (lam*a)
  have E:e=2*lam^2:=e_from_near hp ext lam
  have e1:1/8<e:=by rw [E];nlinarith [sq_nonneg lam,mul_pos (show 0<lam by linarith) (sub_pos.mpr l0)]
  have e2:e<2:=by rw [E];nlinarith [mul_pos (show 0<lam by linarith) (sub_pos.mpr l1)]
  let t:=movedTrial H ε 7 hp ep (by norm_num)
  have B:=moved_energy_match lp hp ep (by norm_num:(0:ℝ)<7) ext (by linarith :0≤lam) l1 e2
  rw [compact_action_equal ep (by norm_num:(0:ℝ)<7),B] at N
  have A:=mul_neg_of_neg_of_pos N (pow_pos lp 5)
  refine ⟨e,⟨e1,e2⟩,t,?_⟩
  simpa only [div_mul_cancel₀ _ (pow_ne_zero 5 lp.ne')] using A

#print axioms moved_energy_match
#print axioms actual_negative_endpoint
end AdS5CFT4.Gauge.RNScalar.Threshold
