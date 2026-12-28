import AdS5CFT4.Gauge.STUUpliftHorizon
/-! Actual full rotating D3 metric (Cvetic et al hep-th/9903214v2
Eq.(2.15)) and decoupling rescaling Eq.(2.18). Convention ℓ_i≥0
and original negative dt·dφ cross term; the corresponding gauge
A_i is negative at finite r in boundary-nonrotating angles.
M=2m, S=sinh α. The supplied rotating D3 spacetime is physical
input, while every metric contribution in the rescaling is derived. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift.Rot
open Real Filter Set AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def qOf(ell:Charge):Charge:=fun i=>(ell i)^2
def Hi(ell:Charge)(r:ℝ)(i:Fin 3):ℝ:=1+(ell i)^2/r^2
def prodH(ell:Charge)(r:ℝ):ℝ:=∏i:Fin 3,Hi ell r i
def rotDelta(ell:Charge)(r:ℝ)(μ:Charge):ℝ:=prodH ell r*(∑i:Fin 3,μ i^2/Hi ell r i)
def black(ell:Charge)(M r:ℝ):ℝ:=prodH ell r-M/r^4
def warp(ell:Charge)(M S r:ℝ)(μ:Charge):ℝ:=sqrt (1+M*S^2/(r^4*rotDelta ell r μ))
def worldNorm(v:Tangent):ℝ:=∑i:Fin 3,v.dx i^2
def angleNorm(ell:Charge)(r:ℝ)(μ:Charge)(v:Tangent):ℝ:=
    ∑i:Fin 3,Hi ell r i*(v.dμ i^2+μ i^2*v.dφ i^2)
def Jrot(ell:Charge)(μ:Charge)(v:Tangent):ℝ:=∑i:Fin 3,ell i*μ i^2*v.dφ i
def rawMetric(ell:Charge)(M S r:ℝ)(μ:Charge)(v:Tangent):ℝ:=
    1/warp ell M S r μ*(-(1-M/(r^4*rotDelta ell r μ))*v.time^2+worldNorm v)+
    warp ell M S r μ*(rotDelta ell r μ/black ell M r*v.radial^2+r^2*angleNorm ell r μ v)-
    2*M*sqrt (1+S^2)/(r^4*rotDelta ell r μ*warp ell M S r μ)*v.time*Jrot ell μ v+
    M/(r^4*rotDelta ell r μ*warp ell M S r μ)*(Jrot ell μ v)^2
def scaledVel(ε:ℝ)(v:Tangent):Tangent:=⟨v.time/ε,ε*v.radial,fun i=>v.dx i/ε,v.dμ,v.dφ⟩
def scaledEll(ε:ℝ)(ell:Charge):Charge:=fun i=>ε*ell i
def pullback(ell:Charge)(M S r:ℝ)(μ:Charge)(v:Tangent)(ε:ℝ):ℝ:=
  rawMetric (scaledEll ε ell) (ε^4*M) (S/ε^2) (ε*r) μ (scaledVel ε v)
def W(ell:Charge)(M S r:ℝ)(μ:Charge)(ε:ℝ):ℝ:=
  sqrt (ε^4+M*S^2/(r^4*rotDelta ell r μ))
def scaledMetric(ell:Charge)(M S r:ℝ)(μ:Charge)(v:Tangent)(ε:ℝ):ℝ:=
    1/W ell M S r μ ε*(-(1-M/(r^4*rotDelta ell r μ))*v.time^2+worldNorm v)+
    W ell M S r μ ε*(rotDelta ell r μ/black ell M r*v.radial^2+r^2*angleNorm ell r μ v)-
    2*M*sqrt (ε^4+S^2)/(r^4*rotDelta ell r μ*W ell M S r μ ε)*v.time*Jrot ell μ v+
    ε^4*M/(r^4*rotDelta ell r μ*W ell M S r μ ε)*(Jrot ell μ v)^2
theorem Hi_pos(ell:Charge)(r:ℝ)(i:Fin 3):0<Hi ell r i:=by unfold Hi;positivity
theorem rotDelta_pos (ell:Charge)(r:ℝ){μ:Charge}(unit:∑i:Fin 3,μ i^2=1):
    0<rotDelta ell r μ:=by
  have E:∃i:Fin 3,μ i≠0:=by by_contra H;push_neg at H;simp [H] at unit
  obtain ⟨i,hi⟩:=E
  have H:0<prodH ell r:=Finset.prod_pos fun j _=>Hi_pos ell r j
  have J:0<∑i:Fin 3,μ i^2/Hi ell r i:=by
    apply Finset.sum_pos' (fun j _=>div_nonneg (sq_nonneg _) (Hi_pos ell r j).le)
    exact ⟨i,Finset.mem_univ _,div_pos (sq_pos_of_ne_zero hi) (Hi_pos ell r i)⟩
  unfold rotDelta;positivity
theorem measured_Hi_scale {ε r:ℝ}(ep:0<ε)(rp:0<r)(ell:Charge)(i:Fin 3):
    Hi (scaledEll ε ell) (ε*r) i=Hi ell r i:=by
  unfold Hi scaledEll
  field_simp [ep.ne',rp.ne'] <;>ring
theorem measured_delta_scale {ε r:ℝ}(ep:0<ε)(rp:0<r)(ell μ:Charge):
    rotDelta (scaledEll ε ell) (ε*r) μ=rotDelta ell r μ:=by
  unfold rotDelta prodH
  simp_rw [measured_Hi_scale ep rp]
theorem measured_black_scale {ε r:ℝ}(ep:0<ε)(rp:0<r)(ell:Charge)(M:ℝ):
    black (scaledEll ε ell) (ε^4*M) (ε*r)=black ell M r:=by
  unfold black prodH
  simp_rw [measured_Hi_scale ep rp]
  field_simp [ep.ne',rp.ne'] <;>ring
theorem measured_warp_scale {ε M S r:ℝ}(ep:0<ε)(mp:0<M)(sp:0<S)(rp:0<r)(ell:Charge){μ:Charge}
    (unit:∑i:Fin 3,μ i^2=1):
    warp (scaledEll ε ell) (ε^4*M) (S/ε^2) (ε*r) μ=W ell M S r μ ε/ε^2:=by
  have Δ:=rotDelta_pos ell r unit
  unfold warp W
  rw [measured_delta_scale ep rp]
  have E:1+ε^4*M*(S/ε^2)^2/((ε*r)^4*rotDelta ell r μ)=
      (ε^4+M*S^2/(r^4*rotDelta ell r μ))/ε^4:=by field_simp [ep.ne',rp.ne',Δ.ne'] <;>ring
  rw [E,sqrt_div (by positivity),show ε^4=(ε^2)^2 by ring,sqrt_sq (sq_nonneg ε)]
theorem measured_boost_scale {ε:ℝ}(ep:0<ε)(S:ℝ):
    sqrt (1+(S/ε^2)^2)=sqrt (ε^4+S^2)/ε^2:=by
  have E:1+(S/ε^2)^2=(ε^4+S^2)/ε^4:=by field_simp [ep.ne'] <;>ring
  rw [E,sqrt_div (by positivity),show ε^4=(ε^2)^2 by ring,sqrt_sq (sq_nonneg ε)]
theorem measured_world_scale {ε:ℝ}(ep:0<ε)(v:Tangent):
    worldNorm (scaledVel ε v)=worldNorm v/ε^2:=by
  unfold worldNorm scaledVel
  simp only [Fin.sum_univ_three,div_pow]
  ring
theorem measured_angles_scale {ε r:ℝ}(ep:0<ε)(rp:0<r)(ell μ:Charge)(v:Tangent):
    angleNorm (scaledEll ε ell) (ε*r) μ (scaledVel ε v)=angleNorm ell r μ v:=by
  unfold angleNorm scaledVel
  simp_rw [measured_Hi_scale ep rp]
theorem measured_J_scale(ε:ℝ)(ell μ:Charge)(v:Tangent):Jrot (scaledEll ε ell) μ (scaledVel ε v)=ε*Jrot ell μ v:=by
  unfold Jrot scaledEll scaledVel
  simp [Fin.sum_univ_three]
  ring
theorem exact_original_pullback {ε M S r:ℝ}(ep:0<ε)(mp:0<M)(sp:0<S)(rp:0<r)(ell:Charge){μ:Charge}
    (unit:∑i:Fin 3,μ i^2=1)(v:Tangent):
    pullback ell M S r μ v ε=scaledMetric ell M S r μ v ε:=by
  unfold pullback rawMetric
  rw [measured_warp_scale ep mp sp rp ell unit,measured_delta_scale ep rp,
    measured_black_scale ep rp,measured_world_scale ep,measured_angles_scale ep rp,measured_J_scale,measured_boost_scale ep]
  simp only [scaledVel]
  have Δ:=rotDelta_pos ell r unit
  have Wp:0<W ell M S r μ ε:=by unfold W;positivity
  unfold scaledMetric
  field_simp [ep.ne',rp.ne',Δ.ne',Wp.ne'] <;>ring
theorem genuine_decoupling {M S r:ℝ}(mp:0<M)(sp:0<S)(rp:0<r)(ell:Charge){μ:Charge}
    (unit:∑i:Fin 3,μ i^2=1)(v:Tangent):
    Tendsto (pullback ell M S r μ v) (𝓝[>] (0:ℝ)) (𝓝 (scaledMetric ell M S r μ v 0)):=by
  have Δ:=rotDelta_pos ell r unit
  have Wp:0<W ell M S r μ 0:=by unfold W;positivity
  have J:ContinuousAt (W ell M S r μ) 0:=by unfold W;fun_prop
  have C:ContinuousAt (scaledMetric ell M S r μ v) 0:=by
    unfold scaledMetric
    fun_prop (disch := first | exact Wp.ne' | positivity)
  have E:pullback ell M S r μ v =ᶠ[𝓝[>] (0:ℝ)] scaledMetric ell M S r μ v:=by
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact exact_original_pullback (show 0<ε from he) mp sp rp ell unit v
  exact (C.tendsto.mono_left nhdsWithin_le_nhds).congr' E.symm
#print axioms exact_original_pullback
#print axioms genuine_decoupling
end AdS5CFT4.Gauge.STUUplift.Rot
