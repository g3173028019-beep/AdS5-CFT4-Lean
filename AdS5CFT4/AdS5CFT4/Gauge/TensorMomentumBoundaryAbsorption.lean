import AdS5CFT4.Gauge.TensorMomentumPhysicalBoundary
/-! The imaginary part of the actual holomorphic thermal response
extends to the strictly positive absorptive spectral density at
every real spatial momentum. UV counterterms are genuinely real
on the Lorentzian boundary. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open Real Complex Set Filter
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open scoped Topology
theorem rk_effective_real {k w:ℝ} {h:0<w} (M:RKMatching k w h):
    M.e^2=((k^2-w^2:ℝ):ℂ):=by
  rw [M.eff]
  have E:(-I*(w:ℂ))^2= -(w:ℂ)^2:=by calc _=I^2*(w:ℂ)^2:=by ring
    _=_:=by rw [I_sq];ring
  rw [E];push_cast;ring
theorem rkCounter_real {k w:ℝ} {h:0<w} (M:RKMatching k w h) (s:ℝ):(counterC M.e s).im=0:=by
  have E:=rk_effective_real M
  unfold counterC;rw [←alphaSq_eq E,←betaSq_eq E]
  unfold alphaSq betaSq
  have T:2*(-((k^2-w^2:ℝ):ℂ)/4)/(s:ℂ)^2+4*(-(((k^2-w^2:ℝ):ℂ)^2)/16)*(Real.log s:ℂ)=
      ((2*(-(k^2-w^2)/4)/s^2+4*(-(k^2-w^2)^2/16)*Real.log s:ℝ):ℂ):=by push_cast;rfl
  rw [T,Complex.ofReal_im]
theorem rkResponse_im {k w:ℝ} {h:0<w} (M:RKMatching k w h):
    (betaC M.e+4*M.b/M.a).im=w/‖M.a‖^2:=by
  have A:=rk_finite_response M
  have B:=Complex.continuous_im.continuousAt.tendsto.comp A
  have T:Tendsto (fun s=>(rkNormalized M s).2.im) (𝓝[>] (0:ℝ)) (𝓝 ((betaC M.e+4*M.b/M.a).im)):=by
    apply B.congr'
    filter_upwards with s
    change ((rkNormalized M s).2-counterC M.e s).im=(rkNormalized M s).2.im
    rw [Complex.sub_im,rkCounter_real,sub_zero]
  exact tendsto_nhds_unique T (actual_k_absorption M).1
theorem tensor_retarded_boundary_absorption (k:ℝ) {w:ℝ} (h:0<w):
    ∃M:RKMatching k w h,
      Tendsto (fun q=>(actualKResponse k q).im) (𝓝[{q:ℂ|0<q.re}] (-I*(w:ℂ))) (𝓝 (w/‖M.a‖^2)) ∧ 0<w/‖M.a‖^2:=by
  obtain ⟨M,A⟩:=actual_kResponse_boundary k h
  have E:=Complex.continuous_im.continuousAt.tendsto.comp A
  rw [rkResponse_im M] at E
  exact ⟨M,E,(actual_k_absorption M).2⟩
#print axioms tensor_retarded_boundary_absorption
end AdS5CFT4.Gauge.TensorMomentum
