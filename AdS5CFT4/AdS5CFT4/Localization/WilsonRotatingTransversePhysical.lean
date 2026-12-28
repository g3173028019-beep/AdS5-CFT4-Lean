import AdS5CFT4.Localization.WilsonRotatingTransverseMetric
import AdS5CFT4.Localization.WilsonRotatingTransverseWave
import AdS5CFT4.Localization.WilsonRotatingBMN
/-! Bind the exact internal Pöschl--Teller scattering solution
to the actual rotating string's quadratic action and original
worldsheet time. The near-boundary phase is different from an
unmodified free sine with the same Dirichlet origin, whereas
the asymptotic massive frequency agrees with the free Penrose
equation. No full two-end quantization. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonRotating

theorem true_normal_potential(k s:ℝ):
    transverseMass k s=k^2*potential (k*s):=by rw [transverseMass,potential,q_sech];ring

def phaseShift(p:ℝ):ℝ:=arctan (1/p)
theorem phase_trig{p:ℝ}(P:0<p):
    sqrt (1+p^2)*cos (phaseShift p)=p ∧ sqrt (1+p^2)*sin (phaseShift p)=1:=by
  have E:sqrt (1+(1/p)^2)=sqrt (1+p^2)/p:=by
    rw [←sqrt_sq (div_nonneg (sqrt_nonneg _) P.le)]
    congr 1
    rw [div_pow,div_pow,sq_sqrt (by positivity)]
    field_simp [P.ne']
    <;>ring
  constructor
  · rw [phaseShift,cos_arctan,E]
    have H:sqrt (1+p^2)≠0:=(sqrt_pos.2 (by positivity)).ne'
    field_simp [P.ne',H]
  · rw [phaseShift,sin_arctan,E]
    have H:sqrt (1+p^2)≠0:=(sqrt_pos.2 (by positivity)).ne'
    field_simp [P.ne',H]

theorem shifted_sine{p:ℝ}(P:0<p)(x:ℝ):
    sqrt (1+p^2)*sin (p*x+phaseShift p)=p*sin (p*x)+cos (p*x):=by
  obtain ⟨A,B⟩:=phase_trig P
  rw [sin_add]
  calc _=sqrt (1+p^2)*cos (phaseShift p)*sin (p*x)+
      sqrt (1+p^2)*sin (phaseShift p)*cos (p*x):=by ring
       _=_:=by rw [A,B,one_mul]

theorem actual_phase{p:ℝ}(P:0<p):
    Tendsto (fun x=>scatter p x-sqrt (1+p^2)*sin (p*x+phaseShift p)) atTop (𝓝 0):=by
  simp_rw [shifted_sine P]
  exact scatter_asymptotic p

def normalWave(k p τ σ:ℝ):ℝ:=cos (k*sqrt (1+p^2)*τ)*scatter p (k*σ)

theorem spatial_second(k p M σ:ℝ):
    deriv (deriv (fun x:ℝ=>M*scatter p (k*x))) σ=
      M*k^2*((potential (k*σ)-(1+p^2))*scatter p (k*σ)):=by
  have D(x:ℝ):HasDerivAt (fun t:ℝ=>M*scatter p (k*t)) (M*k*scatterD p (k*x)) x:=by
    convert (((scatter_first p (k*x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul M) using 1 <;>
      first | rfl | ring
  rw [show deriv (fun x:ℝ=>M*scatter p (k*x))=fun x=>M*k*scatterD p (k*x) from funext (fun x=>(D x).deriv)]
  have E:=(((scatter_second p (k*σ)).comp σ ((hasDerivAt_id' σ).const_mul k)).const_mul (M*k)).deriv
  convert E using 1 <;> first | rfl | ring

theorem actual_normal_wave(k p τ σ:ℝ):
    deriv (deriv (fun t=>normalWave k p t σ)) τ-
      deriv (deriv (fun x=>normalWave k p τ x)) σ+
        transverseMass k σ*normalWave k p τ σ=0:=by
  unfold normalWave
  rw [show (fun t=>cos (k*sqrt (1+p^2)*t)*scatter p (k*σ))=
    fun t=>scatter p (k*σ)*cos (k*sqrt (1+p^2)*t) by funext t;ring,cosSecond,spatial_second,true_normal_potential]
  rw [mul_pow,sq_sqrt (by positivity)]
  ring

theorem actual_boundary(k p τ:ℝ):normalWave k p τ 0=0:=by
  unfold normalWave
  rw [mul_zero,(scatter_boundary p).1,mul_zero]

theorem actual_decaying(a:ℝ)(A:0<a):Tendsto (decayer a) atTop (𝓝 0):=by
  have H:=tanh_lim (by norm_num:0<(1:ℝ))
  simp only [one_mul] at H
  have T: Tendsto (fun x:ℝ=> -a*x) atTop atBot:=by
    simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos A).2 tendsto_id)
  unfold decayer
  simpa only [mul_zero,neg_mul,Function.comp_apply] using (H.const_add a).mul (tendsto_exp_atBot.comp T)

#print axioms actual_normal_wave
#print axioms actual_phase
#print axioms actual_decaying
end AdS5CFT4.Localization.WilsonRotating
