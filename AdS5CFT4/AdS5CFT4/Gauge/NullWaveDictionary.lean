import AdS5CFT4.Gauge.NullWaveResponse
import AdS5CFT4.Gauge.NullWaveBoundary
import AdS5CFT4.Gauge.NullWaveStress
/-! Selected, classical, homogeneous normalizable AdS5 pp-wave.
The first state derivative of the actual regulated HRT-candidate
area and the second null-cut shape derivative are taken in that
order. For a controlled vacuum cut whose real Stokes face fluxes
have the stated decay and UV square-mass limit, the resulting
integrated coefficient matches 2π ∂μ T₊₊ times ∫f². This is first
order about the vacuum, NOT a finite-wave/global HRT or full
operator/general QNEC theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Gauge.NullPlane
open AdS5CFT4.Moduli.Shape (grad regular)
def entropySlope (L G t:ℝ)(F:CutW→ℝ)(l u:CutW):ℝ:=
  L^3*t^2/(8*G)*physicalEnergy F l u
theorem true_entropy_first_response {L G t:ℝ}{F:CutW→ℝ}{l u:CutW}(lp:0<L)(gp:0<G)(lp0:0<l 0)
    (C:regular (Icc l u) F):
    Tendsto (fun μ=>responseExcess L μ t F l u/(4*G)/μ) (𝓝[>] (0:ℝ))
      (𝓝 (entropySlope L G t F l u)):=by
  have E:=(true_wave_first_response (t:=t) lp lp0 C).div_const (4*G)
  have V:L^3*t^2/2*(∫q in Icc l u,q 0*gradNorm F q)/(4*G)=entropySlope L G t F l u:=by
    unfold entropySlope physicalEnergy gradNorm
    ring
  rw [V] at E
  apply E.congr
  intro μ
  ring
theorem shape_second (L G t:ℝ)(F:CutW→ℝ)(l u:CutW):
    deriv (fun t=>deriv (fun s=>entropySlope L G s F l u) t) t=
      L^3/(4*G)*physicalEnergy F l u:=by
  have E(s:ℝ):entropySlope L G s F l u=(L^3/(8*G)*physicalEnergy F l u)*s^2:=by
    unfold entropySlope;ring
  simp_rw [E]
  have A(s:ℝ):deriv (fun x:ℝ=>L^3/(8*G)*physicalEnergy F l u*x^2) s=
      L^3/(8*G)*physicalEnergy F l u*(2*s):=by
    simpa using ((hasDerivAt_pow 2 s).const_mul (L^3/(8*G)*physicalEnergy F l u)).deriv
  simp_rw [A]
  rw [(((hasDerivAt_id' t).const_mul 2).const_mul (L^3/(8*G)*physicalEnergy F l u)).deriv]
  ring
theorem actual_stress_wave_jet {L G z:ℝ}(lp:0<L)(gp:0<G)(zp:0<z):
    HasDerivAt (fun μ=>stress L μ G z 0 0) (L^3/(4*Real.pi*G)) 0:=by
  have E(μ:ℝ):stress L μ G z 0 0=μ*(L^3/(4*Real.pi*G)):=by
    rw [actual_stress lp gp zp]
    norm_num [inject,delta] <;>ring
  simp_rw [E]
  simpa using (hasDerivAt_id' (0:ℝ)).mul_const (L^3/(4*Real.pi*G))
theorem matched_linear_null_coefficient {D:Set ℂ}{R L G z t:ℝ}
    (hD:MeasurableSet D)(bd:D⊆Metric.closedBall (0:ℂ) R){bdy:ℂ→ℝ}(B:Continuous bdy)
    (lp:0<L)(gp:0<G)(zp:0<z){l u:ℕ→CutW}
    (box:∀n,l n≤u n)(lp0:∀n,0<l n 0)
    (H:∀q:CutW,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)
    (C:∀n,regular (Icc (l n) (u n)) (cutGraph D bdy))
    (J:∀n,∀q∈Icc (l n) (u n),∀i:Fin 3,DifferentiableAt ℝ (fun x=>grad (cutGraph D bdy) x i) q)
    (flux:Tendsto (fun n=>derivativeFlux (cutGraph D bdy) (l n) (u n)) atTop (𝓝 0))
    (upper:Tendsto (fun n=>squareFace (cutGraph D bdy) (l n) (u n) 0 (u n 0)) atTop (𝓝 0))
    (boundary:Tendsto (fun n=>squareFace (cutGraph D bdy) (l n) (u n) 0 (l n 0)) atTop
      (𝓝 (∫p:Fin 2→ℝ,(bdy (boundaryPoint (p 0) (p 1)))^2))):
    Tendsto (fun n=>deriv (fun t=>deriv (fun s=>entropySlope L G s (cutGraph D bdy) (l n) (u n)) t) t)
      atTop (𝓝 (2*Real.pi*deriv (fun μ=>stress L μ G z 0 0) 0*
        (∫p:Fin 2→ℝ,(bdy (boundaryPoint (p 0) (p 1)))^2))) :=by
  simp_rw [shape_second]
  rw [(actual_stress_wave_jet lp gp zp).deriv]
  have E:=(controlled_cut_energy hD bd B box lp0 H C J flux upper boundary).const_mul (L^3/(4*G))
  have A:L^3/(4*G)*(2*(∫p:Fin 2→ℝ,(bdy (boundaryPoint (p 0) (p 1)))^2))=
    2*Real.pi*(L^3/(4*Real.pi*G))*(∫p:Fin 2→ℝ,(bdy (boundaryPoint (p 0) (p 1)))^2):=by
      field_simp [gp.ne',Real.pi_ne_zero] <;>ring
  rw [A] at E
  exact E
#print axioms true_entropy_first_response
#print axioms matched_linear_null_coefficient
end AdS5CFT4.Gauge.NullWave
