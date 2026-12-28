import AdS5CFT4.Gauge.STURotatingSquare
/-! Four-form potential of the rotating background in the selected orientation. See arXiv:hep-th/9903214. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift.Rot
open Real Filter Set AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def rawBt(ell:Charge)(M S r:ℝ)(μ:Charge):ℝ:=
  -(1-1/(warp ell M S r μ)^2)*sqrt (1+S^2)/S
def rawBa(ell:Charge)(M S r:ℝ)(μ:Charge)(i:Fin 3):ℝ:=
  (1-1/(warp ell M S r μ)^2)*ell i*μ i^2/S
def pulledBt(ell:Charge)(M S r:ℝ)(μ:Charge)(ε:ℝ):ℝ:=
  rawBt (scaledEll ε ell) (ε^4*M) (S/ε^2) (ε*r) μ/ε^4
def pulledBa(ell:Charge)(M S r:ℝ)(μ:Charge)(ε:ℝ)(i:Fin 3):ℝ:=
  rawBa (scaledEll ε ell) (ε^4*M) (S/ε^2) (ε*r) μ i/ε^3
def gaugeShift(S ε:ℝ):ℝ:=sqrt (ε^4+S^2)/(S*ε^4)
def regBt(ell:Charge)(M S r:ℝ)(μ:Charge)(ε:ℝ):ℝ:=pulledBt ell M S r μ ε+gaugeShift S ε
def continuousBt(ell:Charge)(M S r:ℝ)(μ:Charge)(ε:ℝ):ℝ:=
  sqrt (ε^4+S^2)/(S*(W ell M S r μ ε)^2)
def continuousBa(ell:Charge)(M S r:ℝ)(μ:Charge)(ε:ℝ)(i:Fin 3):ℝ:=
  (1-ε^4/(W ell M S r μ ε)^2)*ell i*μ i^2/S
theorem actual_B4_pullback {ε M S r:ℝ}(ep:0<ε)(mp:0<M)(sp:0<S)(rp:0<r)(ell:Charge){μ:Charge}
    (unit:∑i,μ i^2=1):
    regBt ell M S r μ ε=continuousBt ell M S r μ ε ∧
    ∀ i,pulledBa ell M S r μ ε i=continuousBa ell M S r μ ε i:=by
  have Δ:=rotDelta_pos ell r unit
  have Wp:0<W ell M S r μ ε:=by unfold W;positivity
  constructor
  · unfold regBt pulledBt rawBt gaugeShift continuousBt
    rw [measured_warp_scale ep mp sp rp ell unit,measured_boost_scale ep]
    field_simp [ep.ne',sp.ne',Wp.ne'] <;>ring
  · intro i
    unfold pulledBa rawBa continuousBa
    rw [measured_warp_scale ep mp sp rp ell unit]
    unfold scaledEll
    field_simp [ep.ne',sp.ne',Wp.ne'] <;>ring
theorem actual_B4_right_limit {M S r:ℝ}(mp:0<M)(sp:0<S)(rp:0<r)(ell:Charge){μ:Charge}
    (unit:∑i,μ i^2=1):
    Tendsto (regBt ell M S r μ) (𝓝[>] (0:ℝ)) (𝓝 (r^4*rotDelta ell r μ/(M*S^2))) ∧
    ∀ i,Tendsto (fun ε=>pulledBa ell M S r μ ε i) (𝓝[>] (0:ℝ)) (𝓝 (ell i*μ i^2/S)):=by
  have Δ:=rotDelta_pos ell r unit
  have Wp:0<W ell M S r μ 0:=by unfold W;positivity
  have WC:ContinuousAt (W ell M S r μ) 0:=by unfold W;fun_prop
  constructor
  · have C:ContinuousAt (continuousBt ell M S r μ) 0:=by unfold continuousBt;fun_prop (disch := positivity)
    have V:continuousBt ell M S r μ 0=r^4*rotDelta ell r μ/(M*S^2):=by
      unfold continuousBt W
      norm_num
      rw [sqrt_sq sp.le,sq_sqrt (by positivity)]
      field_simp [mp.ne',sp.ne',rp.ne',Δ.ne'] <;>ring
    have T:=C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    rw [V] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (actual_B4_pullback he mp sp rp ell unit).1.symm
  · intro i
    have C:ContinuousAt (fun ε=>continuousBa ell M S r μ ε i) 0:=by unfold continuousBa;fun_prop (disch := positivity)
    have T:=C.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    have V:continuousBa ell M S r μ 0 i=ell i*μ i^2/S:=by simp [continuousBa]
    rw [V] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (actual_B4_pullback he mp sp rp ell unit).2 i |>.symm
 
theorem constant_shift_derivative(S ε r:ℝ):deriv (fun _ :ℝ=>gaugeShift S ε) r=0:=by simp
def throatBt(ell:Charge)(L r:ℝ)(μ:Charge):ℝ:=r^4*rotDelta ell r μ/L^4
def throatBa(ell:Charge)(L h:ℝ)(μ:Charge)(i:Fin 3):ℝ:=ell i*μ i^2/boost ell L h
theorem physical_B4_limit {L h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r)(ell:Charge){μ:Charge}(unit:∑i,μ i^2=1):
    Tendsto (regBt ell (mass ell h) (boost ell L h) r μ) (𝓝[>] (0:ℝ)) (𝓝 (throatBt ell L r μ)) ∧
    ∀i,Tendsto (fun ε=>pulledBa ell (mass ell h) (boost ell L h) r μ ε i) (𝓝[>] (0:ℝ)) (𝓝 (throatBa ell L h μ i)):=by
  have E:=actual_B4_right_limit (mass_pos ell hp) (boost_pos ell lp hp) rp ell unit
  rw [measured_scale ell lp hp] at E
  exact E
#print axioms actual_B4_pullback
#print axioms physical_B4_limit
end AdS5CFT4.Gauge.STUUplift.Rot
