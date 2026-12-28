import AdS5CFT4.Gauge.SphereTensorEFCurrent
import AdS5CFT4.Gauge.SphereTensorBoundary
/-! The classical EH tensor source convention is the same per-unit
polarization (norm²=2) as xy shear. The retarded inward-flux readout
1/(16πG5) is the two-derivative prescription. The static solution is
actual; the dynamic-to-static matching is an explicit limit premise
until the complex Volterra construction is bound. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor
open Real Complex Filter Set
open scoped Topology
def entropy (H G:ℝ):ℝ := H^3/(4*G)
def eta (H G A:ℝ):ℝ := H^3/(16*π*G)*A^2
theorem finite_volume_ratio {L H G:ℝ}(hp:0<H)(hg:0<G)(ha:2<H^2/L^2):
    eta H G (physicalResponse L H ha H)/entropy H G =
      (physicalResponse L H ha H)^2/(4*π) ∧
    0<eta H G (physicalResponse L H ha H)/entropy H G ∧
    eta H G (physicalResponse L H ha H)/entropy H G < 1/(4*π):=by
  have E:eta H G (physicalResponse L H ha H)/entropy H G =
      (physicalResponse L H ha H)^2/(4*π):=by
    unfold eta entropy
    field_simp [hp.ne',hg.ne',Real.pi_ne_zero] <;> ring
  refine ⟨E,?_,?_⟩ <;> rw [E]
  · exact div_pos (sq_pos_of_pos (actual_horizon_bound hp ha).1) (by positivity)
  · apply div_lt_div_of_pos_right _ (by positivity)
    obtain ⟨A,B⟩:=actual_horizon_bound hp ha
    nlinarith [mul_pos A (sub_pos.mpr B)]
theorem actual_Kubo {L H G:ℝ}(hp:0<H)(hg:0<G)(ha:2<H^2/L^2)
    (u v:ℝ→ℝ→ℂ) (r:ℝ)
    (J:∀ω:ℝ, ω≠0→flux L H ω (u ω) (v ω) r= -ω*H^3*Complex.normSq (u ω H))
    (A:Tendsto (fun ω=>u ω H) (𝓝[≠] 0) (𝓝 ((physicalResponse L H ha H:ℝ):ℂ))):
    Tendsto (fun ω=> -flux L H ω (u ω) (v ω) r/(16*π*G*ω))
      (𝓝[≠] 0) (𝓝 (eta H G (physicalResponse L H ha H))):=by
  have B:Tendsto (fun ω=>Complex.normSq (u ω H)) (𝓝[≠] 0)
      (𝓝 ((physicalResponse L H ha H)^2)):=by
    have C:=Complex.continuous_normSq.continuousAt.tendsto.comp A
    simpa [Function.comp_def,Complex.normSq_apply,pow_two] using C
  have K:=B.const_mul (H^3/(16*π*G))
  unfold eta
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with ω hω
  have h:ω≠0:=by simpa using hω
  rw [J ω h]
  field_simp [Real.pi_ne_zero,hg.ne',h]
  <;> ring
#print axioms finite_volume_ratio
#print axioms actual_Kubo
end AdS5CFT4.Gauge.SphereTensor
