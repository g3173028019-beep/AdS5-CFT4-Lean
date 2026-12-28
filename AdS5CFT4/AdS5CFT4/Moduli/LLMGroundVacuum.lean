import AdS5CFT4.Moduli.LLMDiskConvolution
import AdS5CFT4.Moduli.LLMFermionDroplet

/-! End-to-end vacuum: the ground occupation, actual planar convolution,
quantized RR flux and LLM Lorentzian metric in the global throat chart. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open AdS4CFT3.D4FluxHalfBPSFermiSea AdS5CFT4.Perturbative.Penrose
open Real Metric MeasureTheory
def fieldMetric(D:Set ℂ)(r y:ℝ)(v w:GlobalVel)(vr vy wr wy:ℝ):ℝ:=
  let z:=zfield D (r:ℂ) y
  let V:ℝ:=(∫p in D,r*VY (r-p.re) (-p.im) y);
  -hInv y z*(v.dt+V*(v.dψ+v.dt))*(w.dt+V*(w.dψ+w.dt))+
    (vr*wr+vy*wy+r^2*(v.dψ+v.dt)*(w.dψ+w.dt))/hInv y z+
    spherePlus y z*d4 v.dn w.dn+sphereMinus y z*d4 v.dk w.dk
theorem disk_metric{R r y:ℝ}(hR:0≤R)(hr:0≤r)(hy:0<y)(v w:GlobalVel)(vr vy wr wy:ℝ):
    fieldMetric (ball 0 R) r y v w vr vy wr wy=LLMmetric R r y v w vr vy wr wy:=by
  obtain ⟨z,V⟩:=disk_convolution hR hr hy
  unfold fieldMetric LLMmetric;rw [z,←V];rfl
theorem true_ground_vacuum{gs α rr L ρ θ:ℝ}(hg:0<gs)(ha:0<α)(hr:0<rr)(hl:0<L)
    (rh:0<ρ)(th:0<θ)(upperθ:θ<π/2)(h:ℝ)(N:ℕ)
    (flux:magneticFiveFlux gs h (L^4) rr=(2*π)^4*α^2*N)(v w:GlobalVel):
    let R:=L^2
    let D:=occupied (2*π*gs*α^2) (ground N)
    fieldMetric D (radius R ρ θ) (height R ρ θ) v w
      (dr R ρ θ v.dρ v.dθ) (dy R ρ θ v.dρ v.dθ)
      (dr R ρ θ w.dρ w.dθ) (dy R ρ θ w.dρ w.dθ)=global L ρ θ v w:=by
  dsimp only
  rw [ground_disk (by positivity),quantized_edge hg ha hr h N L hl.le flux]
  have co:0<cos θ:=cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],upperθ⟩
  have si:0<sin θ:=sin_pos_of_pos_of_lt_pi th (by linarith [pi_pos])
  have sh:0<sinh ρ:=sinh_pos_iff.mpr rh
  rw [disk_metric (sq_nonneg _) (by unfold radius;positivity [cosh_pos ρ]) (by unfold height;positivity)]
  exact global_metric hl rh th upperθ v w
#print axioms true_ground_vacuum
end AdS5CFT4.Moduli.LLM
